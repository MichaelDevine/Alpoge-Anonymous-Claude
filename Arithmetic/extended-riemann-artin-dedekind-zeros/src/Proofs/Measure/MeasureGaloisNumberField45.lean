module

public import Proofs.Measure.MeasurableMeasureGalois3
public import Proofs.Measure.MeasureGaloisNumberFieldLe41
public import Proofs.Measure.MeasureGaloisNumberFieldLe121
public import Proofs.Galois.GaloisNumberFieldDistEq7
public import Proofs.ZMod.ZmodLogSqrtLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs34
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_5883 (E : AuxNs3964 L) {m r r' q : ℕ} (h : E.AuxNs421 m r q) (hr : r' ≤ r) : E.AuxNs421 m r' q :=
  ⟨h.1, le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right E.p.1.P.prop.pos hr)) h.2.1, h.2.2⟩

theorem aux_le_lem_4979 (E : AuxNs3964 L) {m r q : ℕ} (h : E.AuxNs421 m r q) : (q : ℝ) ≤ E.top := by
  have h_step_2954 : 0 < E.Υ := pow_pos E.p.1.P.prop.pos _
  rcases h.2.2 with h' | h'
  · exact_mod_cast (Nat.le_mul_of_pos_right q h_step_2954).trans h'
  · exact_mod_cast h'.le

open Classical in
theorem le_of_alg_hom_lem_4 (E : AuxNs3964 L) (f : AuxNs2220 L) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.algHomFinsetSumDef_4 f V ≤ E.aux_sym_134 f := by
  unfold algHomFinsetSumDef_4 aux_sym_134
  rw [← Finset.sum_product' (f := fun τ j => f τ j)]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

def aux_sym_2517 (f : AuxNs2220 L) : AuxNs4072 L := fun τ j k => if k < f τ j then 1 else 0

theorem aux_eq_lem_3587 (E : AuxNs3964 L) (f : AuxNs2220 L) : E.aux_sym_8338 (aux_sym_2517 f) = E.aux_sym_205 f := by
  funext τ k μ
  unfold aux_sym_8338 aux_sym_205 aux_sym_2517
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem sum_le_lem_402 {Y : Type} [MetricSpace Y] [aux_sym_10020 Y] [AuxNs355 Y] {κ : Type} (s : Finset κ)
    (u : κ → Y) : aux_sym_2804 (aux_sym_4518 s u) ≤ ∑ i ∈ s, aux_sym_2804 (u i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (aux_sym_9833.AuxNs1673.aux_le_lem_1798 _ _).trans (add_le_add le_rfl ih)

theorem card_le_lem_256 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → aux_sym_4209 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)), (∀ i, E.AuxNs2627 m (a i) (q i)) → (∀ i, AuxNs2909 (X i)) →
      aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 a q X)) ≤ Fintype.card ν * (2 * E.Z ^ 2) := by
  obtain ⟨c₁, h₁⟩ := AuxNs1747.aux_le_lem_8655 (L := L)
  obtain ⟨c₂, h₂⟩ := AuxNs1747.aux_le_lem_9199 (L := L)
  refine ⟨c₁ + c₂, fun E hE ν _ _ m a q _ X ha hX => ?_⟩
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have hT : (E.sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [E.sc.aux_sym_5686])
  have hi : ∀ i, aux_sym_2804 (E.ℛ.aux_sym_3555 (a i) (q i) (X i)) ≤ 2 * E.Z ^ 2 := by
    intro i
    rw [← aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 E.S]
    have hsq := h₁ E (hE.mono (by omega)) m (q i) (a i) (X i) (ha i) (hX i)
    have hg := h₂ E (hE.mono (by omega)) m (a i) (ha i).2.2.2.1 (ha i).2.2.1
    have h0 := aux_sym_6881 (E.aux_sym_74 (a i) (q i) (X i))
    have h_step_1067 : E.Z ^ 3 + 1 ≤ (2 * E.Z ^ 2) ^ 2 := by nlinarith
    nlinarith
  rw [aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 E.S]
  unfold finsetDef_88
  refine (sum_le_lem_402 _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hi i).trans ?_
  rw [nsmul_eq_mul, Finset.card_univ]

theorem eq_of_matrix_lem_762 (E : AuxNs3964 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) {r r' : ℕ} (hr : r' ≤ r) {q' : ℕ}
    (W : aux_sym_1797 → aux_sym_8728 E.w.D q') {q : ι → ℕ} (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (i : ι) (o : aux_sym_1797)
    (h : E.aux_sym_81 r W o = E.matrixSumDef_18 G r X i o) : E.aux_sym_81 r' W o = E.matrixSumDef_18 G r' X i o := by
  funext d
  have hd := congrArg (ZMod.castHom (pow_dvd_pow E.P hr) (ZMod (E.P ^ r'))) (congrFun h d)
  simpa [aux_sym_81, matrixSumDef_18, zmodDef_268, Finset.sum_apply, map_sum, map_zsmul, map_intCast,
    ZMod.cast_mul (pow_dvd_pow E.P hr), ZMod.cast_intCast (pow_dvd_pow E.P hr)] using hd

theorem eq_of_matrix_lem_760 (E : AuxNs3964 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {q q' : ι → ℕ}
    (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (X' : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q' i)) (i : ι) (o : aux_sym_1797)
    (h : ∀ j, G i j ≠ 0 → E.aux_sym_81 r (X j) o = E.aux_sym_81 r (X' j) o) : E.matrixSumDef_18 G r X i o = E.matrixSumDef_18 G r X' i o := by
  unfold matrixSumDef_18
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : G i j = 0
  · simp [hj]
  · rw [h j hj]

theorem aux_sym_5894 {μ : Type} [DecidableEq μ] {G : Matrix (Option μ) (Option μ) ℤ} (hG : G = 1 ∨ G = matrixOptionDef_8 μ)
    (i j : Option μ) (h : G i j ≠ 0) : j = i ∨ j = none := by
  rcases hG with rfl | rfl
  · by_contra hc
    push_neg at hc
    exact h (Matrix.one_apply_ne (Ne.symm hc.1))
  · unfold matrixOptionDef_8 at h
    split_ifs at h with h'
    · rcases h' with h' | h'
      · exact Or.inl h'.symm
      · exact Or.inr h'.2
    · exact absurd rfl h

theorem option_eq_lem_21 (E : AuxNs3964 L) (r : ℕ) {q : ℕ} (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (i : Option Empty) (ω : aux_sym_1797) :
    E.matrixSumDef_18 1 r (fun _ : Option Empty => X) i ω = E.aux_sym_81 r X ω := by
  cases i with
  | some e => exact e.elim
  | none =>
    have hd : (default : Option Empty) = none := rfl
    simp [matrixSumDef_18, Fintype.sum_option, hd]

theorem le_of_dist_lem_28 (E : AuxNs3964 L) {κ k : ℕ} {N : ℝ} (hN : N ≤ E.Z ^ κ) (x y x' y' : E.S.R.F)
    (hx : dist x x' ≤ (E.Z ^ (k + κ + 4))⁻¹) (hy : dist y y' ≤ (E.Z ^ (k + κ + 4))⁻¹)
    (hnx : aux_sym_2804 x ≤ N * (2 * E.Z ^ 2)) (hny : aux_sym_2804 y' ≤ N * (2 * E.Z ^ 2))
    (h : aux_sym_6129 x' y' ≤ (E.Z ^ (k + κ + 4))⁻¹) : aux_sym_6129 x y ≤ (E.Z ^ k)⁻¹ := by
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  set ε := (E.Z ^ (k + κ + 4))⁻¹
  set C := N * (2 * E.Z ^ 2)
  have e1 : aux_sym_6129 x y ≤ aux_sym_6129 x y' + C * ε := by
    have := abs_le.1 (aux_le_lem_3977 x y y')
    nlinarith [aux_sym_6881 x, dist_nonneg (x := y) (y := y')]
  have e2 : aux_sym_6129 x y' ≤ aux_sym_6129 x' y' + C * ε := by
    have h' := aux_le_lem_3977 y' x x'
    rw [aux_sym_876 y' x, aux_sym_876 y' x'] at h'
    have := abs_le.1 h'
    nlinarith [aux_sym_6881 y', dist_nonneg (x := x) (y := x')]
  have hC : 1 + 2 * C ≤ E.Z ^ κ * E.Z ^ 4 := by
    have h_step_10123 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
    have : C ≤ E.Z ^ κ * (2 * E.Z ^ 2) := mul_le_mul_of_nonneg_right hN (by positivity)
    have h4 : 1 + 4 * E.Z ^ 2 ≤ E.Z ^ 4 := by
      have hz2 : 10000 ≤ E.Z ^ 2 := by nlinarith
      rw [show E.Z ^ 4 = E.Z ^ 2 * E.Z ^ 2 by ring]
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ E.Z ^ κ)
    nlinarith
  have hε : ε = (E.Z ^ k)⁻¹ / (E.Z ^ κ * E.Z ^ 4) := by
    simp only [ε]
    rw [pow_add, pow_add]
    ring
  calc aux_sym_6129 x y ≤ aux_sym_6129 x' y' + 2 * C * ε := by linarith
    _ ≤ ε + 2 * C * ε := by linarith
    _ = (E.Z ^ k)⁻¹ * (1 + 2 * C) / (E.Z ^ κ          * E.Z ^ 4) := by rw [hε]; ring
    _ ≤ (E.Z ^ k)⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hC (by        positivity)

theorem aux_le_lem_233 (E : AuxNs3964 L) (k : ℕ) (hcR : k + 8 ≤ E.aux_sym_2847) (hZT : E.Z ≤ E.sc.T) :
    E.sc.e * E.sc.T ^ 2 * (E.g.β * E.Z ^ 3) ≤ E.g.β * (E.Z ^ (k + 3))⁻¹ := by
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have he : E.sc.e ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
  have h_step_10953 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) E.aux_sym_7415.1.2.2.2.1
  have he0 := E.sc.aux_sym_1729
  have h_step_6239 : E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 6) ≤ 1 := by
    have h1 : E.Z ^ (k + 6) ≤ E.sc.T ^ (k + 6) := pow_le_pow_left₀ (by linarith) hZT _
    have h2 : E.sc.T ^ (k + 8) ≤ E.sc.T ^ E.aux_sym_2847 := pow_le_pow_right₀ (by linarith) hcR
    have h3 : E.sc.e * E.sc.T ^ E.aux_sym_2847 ≤ 1 := by
      rw [← le_div_iff₀ (by positivity), one_div]; exact he
    calc E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 6) ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ (k + 6) := by gcongr
      _ = E.sc.e * E.sc.T ^ (k + 8) := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.aux_sym_2847 := by gcongr
      _ ≤ 1 := h3
  have h_step_45489 : (E.Z ^ (k + 3))⁻¹ = E.Z ^ 3 / E.Z ^ (k + 6) := by
    rw [show k + 6 = (k + 3) + 3 by omega, pow_add E.Z (k + 3) 3,
      div_mul_cancel_right₀ (by positivity : E.Z ^ 3 ≠ 0)]
  rw [h_step_45489]
  have hpos : 0 < E.Z ^ (k + 6) := by positivity
  have h1 : E.sc.e * E.sc.T ^ 2 ≤ 1 / E.Z ^ (k + 6) := by
    rw [le_div_iff₀ hpos]; linarith [h_step_6239]
  calc E.sc.e * E.sc.T ^ 2 * (E.g.β * E.Z ^ 3) ≤ 1 / E.Z ^ (k + 6) * (E.g.β * E.Z ^ 3) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg (by linarith) (by positivity))
    _ = E.g.β * (E.Z ^ 3 / E.Z ^ (k + 6)) := by ring

theorem card_le_lem_124 (E : AuxNs3964 L) (k : ℕ) (hβ : 1 ≤ E.g.β) :
    (E.auxDef_252.card : ℝ) * (2 * (E.g.β * (E.Z ^ (k + 3))⁻¹)) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have hcard := AuxNs3630.card_le_lem_215 E
  have h_step_45489 : (E.Z ^ (k + 3))⁻¹ = (E.Z ^ k)⁻¹ / E.Z ^ 3 := by rw [pow_add, mul_inv, div_eq_mul_inv]
  rw [h_step_45489]
  have h1 : (E.auxDef_252.card : ℝ) * 2 ≤ E.Z ^ 3 := by nlinarith
  have aux_sym_6142 : 0 < (E.Z ^ k)⁻¹ := by positivity
  rw [show (E.auxDef_252.card : ℝ) * (2 * (E.g.β * ((E.Z ^ k)⁻¹ / E.Z ^ 3))) =
    E.g.β * (E.Z ^ k)⁻¹ * ((E.auxDef_252.card : ℝ) * 2 / E.Z ^ 3) by ring]
  have h2 : (E.auxDef_252.card : ℝ) * 2 / E.Z ^ 3 ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
  exact le_trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith) aux_sym_6142.le)) (le_of_eq (mul_one _))

theorem le_of_alg_hom_finset_lem_3 (E : AuxNs3964 L) (f : AuxNs2220 L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    AuxNs3630.algHomFinsetDef_5 E f A τ j ≤ f τ j := by
  simp only [AuxNs3630.algHomFinsetDef_5]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

theorem eq_zero_of_alg_hom_finset_lem_3 (E : AuxNs3964 L) (f : AuxNs2220 L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) {j : ℕ}
    (hj : E.aux_sym_7328 ≤ j) : AuxNs3630.algHomFinsetDef_5 E f A τ j = 0 := by
  simp only [AuxNs3630.algHomFinsetDef_5]
  rw [if_neg (fun h => absurd h.1 (by omega))]

end aux_sym_10207.AuxNs3964.MeasureGaloisNs34

end
