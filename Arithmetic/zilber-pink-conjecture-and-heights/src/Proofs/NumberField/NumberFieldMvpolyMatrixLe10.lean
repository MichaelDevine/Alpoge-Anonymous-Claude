import Proofs.NumberField.NumberFieldMvpolyPowerSeries2
import Proofs.General.AuxLeLemmas29

noncomputable section
namespace aux_sym_5167.AuxNs108
open MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.One aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_4157 (ht)

namespace AuxNs1516

theorem aux_sym_6339 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem aux_le_lem_2100 {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) : 1 ≤ aux_decl_136 c := by
  unfold aux_decl_136
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => aux_sym_6339 (c k)]

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_5167.V.aux_sym_7037.aux_sym_388 g P) (hg : g ≤ g') :
    aux_sym_5167.V.aux_sym_7037.aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem aux_sym_7553 {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} {𝓛 : AuxNs455 σ r} {g g' : ℕ} (h : 𝓛.AuxNs32 g)
    (hg : g ≤ g') : 𝓛.AuxNs32 g' :=
  ⟨h.1.trans hg, fun i => aux_sym_6714 (h.2.1 i) hg, fun i => aux_sym_6714 (h.2.2 i) hg⟩

theorem aux_lem_22205 {σ K : Type} [Field K] [NumberField K] {e e' : ℕ} {r r' : ℝ} {t : σ → K}
    (h : mvpolyDef_257 e r t) (he : e ≤ e') (hr : r ≤ r') : mvpolyDef_257 e' r' t := by
  obtain ⟨H, hH, aux_sym_8921, hc, aux_sym_398⟩ := h
  exact ⟨H, hH, aux_sym_8921.trans he, fun α => (hc α).trans hr, aux_sym_398⟩

theorem of_number_field_lem_9 {K : Type} [Field K] [NumberField K] {s e : ℕ} {r : ℝ} {t : Fin s → K} (i : Fin s)
    (hi : t i = 0) (he : 1 ≤ e) (hr : 0 ≤ r) : mvpolyDef_257 e r t := by
  classical
  refine ⟨X i, X_ne_zero i, by rw [totalDegree_X]; exact he, fun α => ?_, by simp [hi]⟩
  rw [coeff_X]
  split_ifs <;> simp [aux_sym_4157.ht, Height.logHeight₁_one, Height.logHeight₁_zero, hr]

theorem lin_indep_of_matrix_lem_2 {k : Type} [Field k] {d : ℕ} {𝓛 : AuxNs455 (Fin d) 0} {c : 𝓛.γ → k}
    {a : Fin d → k} {v : Matrix (Fin 𝓛.s) (Fin d) k} (aux_sym_6589 : mvpolyMatrixSumDef_7 𝓛 c a v) : LinearIndependent k v.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h0 := congrFun hg (𝓛.e j)
  simp only [Matrix.row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, aux_sym_6589.1, Pi.zero_apply] at h0
  simpa using h0

theorem aux_sym_2026 {J A C : ℝ} {n s : ℕ} (hs : 0 < s) (h_step_35628 : 0 ≤ J) (aux_sym_6589 : J / (n + 2) ≤ A)
    (hC : 2 * (n + 2) * C ≤ J) : J / ((2 * (n + 2) : ℕ) : ℝ) ≤ s * A - C := by
  have h_step_37854 : 0 ≤ A := le_trans (div_nonneg h_step_35628 (by positivity)) aux_sym_6589
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsA : A ≤ s * A := le_mul_of_one_le_left h_step_37854 hs1
  have h_step_6520 : J / (n + 2) = J / (2 * (n + 2)) + J / (2 * (n + 2)) := by
    field_simp; ring
  have h_step_32698 : C ≤ J / (2 * (n + 2)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  push_cast
  linarith

theorem sum_le_of_card_lem_4 {ι : Type} [Fintype ι] (h : ι → ℝ) {C d : ℕ} {J : ℝ}
    (h_step_12338 : ∀ i, h i ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) (hcard : Fintype.card ι ≤ 2 * C) (hC : 6 ≤ C)
    (hD : 16 * d ^ 2 ≤ C) (aux_sym_5952 : 1 ≤ J) : ∑ i, h i ≤ ((C ^ 3 : ℕ) : ℝ) * J := by
  have hC' : (6 : ℝ) ≤ C := by exact_mod_cast hC
  have hD' : 16 * (d : ℝ) ^ 2 ≤ C := by exact_mod_cast hD
  have h_step_24792 : (Fintype.card ι : ℝ) ≤ 2 * C := by exact_mod_cast hcard
  have aux_sym_7333 : 0 ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C := by
    have : (0 : ℝ) ≤ J + 1 := by linarith
    positivity
  have h1 : (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * C * J / 8 :=
    calc (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * (C / 16) * (2 * J) := by
          gcongr
          · linarith
          · linarith
      _ = C * C * J / 8 := by ring
  have h2 : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 * J := by
    have aux_sym_2909 : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 := by
      have : (0 : ℝ) ≤ (C : ℝ) ^ 2 := by positivity
      nlinarith
    nlinarith
  have h3 : 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1)) ≤ 2 * C * (C * C * J / 8) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  push_cast
  calc ∑ i, h i ≤ ∑ _i : ι, ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := Finset.sum_le_sum fun i _ => h_step_12338 i
    _ = (Fintype.card ι : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := mul_le_mul_of_nonneg_right h_step_24792 aux_sym_7333
    _ ≤ (C : ℝ) ^ 3 * J := by nlinarith

theorem aux_le_lem_7176 {G Q M : ℕ} {H S J : ℝ} (hG : G ≤ 2 ^ 2 ^ M) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (aux_sym_5952 : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (G : ℝ) * H ≤ J / (Q + 1) := by
  have h1 : (((Q + 1) * G : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast aux_le_lem_7534 hG
  push_cast at h1 aux_sym_5952
  rw [le_div_iff₀ (by positivity)]
  calc (G : ℝ) * H * (Q + 1) = ((Q : ℝ) + 1) * G * H := by ring
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * H := mul_le_mul_of_nonneg_right h1 hH
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * (H + S) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ J := aux_sym_5952

theorem aux_le_lem_10650 {Q M : ℕ} {H S J : ℝ} (hH : 1 ≤ H) (hS : 0 ≤ S)
    (aux_sym_5952 : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (M : ℝ) ≤ J ∧ 1 ≤ J := by
  have hP : (M : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast aux_le_lem_3904 Q M
  have hP1 : (1 : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hle : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) * (H + S) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  exact ⟨by linarith, by linarith⟩

end AuxNs1516

theorem aux_lem_22236 : AuxNs4864 := by
  intro aux_sym_9614 aux_sym_2575 h_step_39657 h_step_10155 h_step_21670 h_step_34840 h_step_6722 h_step_19722 h_step_54099 k F _ _ _ _ _ d n L Q x₀ 𝓛 c hd hx0 hx1 hsize h_step_37160 hs hL h_step_38176
    aux_sym_5952
  have h_step_17493 : 6 ≤ aux_sym_471 d := AuxNs1516.aux_le_lem_6787 d
  have h_step_41877 : 16 * d ^ 2 ≤ aux_sym_471 d := AuxNs1516.aux_le_lem_9055 d
  have h_step_366 : 4 * (n + 2) * aux_sym_471 d ≤ auxDef_7008 d n L := (AuxNs1516.aux_le_lem_2642 d n L).2
  have hS0 : 0 ≤ numberFieldFinrankLogDef_10 (2 ^ 2 ^ auxDef_7008 d n L) k := le_trans zero_le_one ((aux_sym_9614 k).2 _).1
  obtain ⟨h_step_6228, hJ1⟩ := AuxNs1516.aux_le_lem_10650 (AuxNs1516.aux_le_lem_2100 c) hS0 aux_sym_5952
  have h_step_35628 : 0 ≤ ht x₀ := by linarith
  by_cases hz : ∃ i, aux_sym_10132 k d x₀ (𝓛.e i) = 0
  · obtain ⟨i, hi⟩ := hz
    exact AuxNs1516.of_number_field_lem_9 (t := aux_sym_10132 k d x₀ ∘ 𝓛.e) i hi Nat.one_le_two_pow
      (div_nonneg h_step_35628 (by positivity))
  simp only [not_exists] at hz
  obtain ⟨v, aux_sym_6589⟩ := h_step_39657 k d 𝓛 c _ h_step_37160
  obtain ⟨N, ξ, hN, hξ, h_step_9445⟩ := h_step_19722 d
  have hg1 : 2 ^ 2 ^ L ≤ max (2 ^ 2 ^ L) (aux_sym_471 d) := le_max_left _ _
  have hg2 : aux_sym_471 d ≤ max (2 ^ 2 ^ L) (aux_sym_471 d) := le_max_right _ _
  have hsize' := AuxNs1516.aux_sym_7553 hsize hg1
  rcases h_step_10155 d k d _ N 𝓛 c _ v ξ le_rfl hsize' h_step_37160 aux_sym_6589 fun i => AuxNs1516.aux_sym_6714 (hξ i) hg2 with
    hrel | h_step_47011
  ·
    have h_step_21305 := AuxNs1516.aux_le_lem_10311 aux_sym_2575 d n L
    exact AuxNs1516.aux_lem_22205 hrel h_step_21305
      (AuxNs1516.aux_le_lem_7176 h_step_21305 (by linarith [AuxNs1516.aux_le_lem_2100 c]) hS0 aux_sym_5952)
  have hG := h_step_9445 k F x₀ 𝓛.s v hd hx0 hx1 (AuxNs1516.lin_indep_of_matrix_lem_2 aux_sym_6589) h_step_47011
  obtain ⟨r, h_step_9654, c', x, V, A, f, hr, hsr, h_step_47718, h_step_19900, hc', h_step_31185, h_step_18269, hxf, hxP⟩ :=
    h_step_21670 k d _ (aux_sym_471 d) N 𝓛 c _ v ξ (by omega) hg2 hsize' h_step_37160 aux_sym_6589 hξ hz
  have h_step_23322 : 2 * ((n : ℝ) + 2) * (aux_sym_471 d : ℝ) ≤ ht x₀ := by
    have h4 : ((4 * (n + 2) * aux_sym_471 d : ℕ) : ℝ) ≤ (auxDef_7008 d n L : ℝ) := by exact_mod_cast h_step_366
    push_cast at h4
    have : 0 ≤ ((n : ℝ) + 2) * (aux_sym_471 d : ℝ) := by positivity
    nlinarith
  have hle : ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) ≤ 𝓛.s * aux_sym_5624 x₀ - aux_sym_471 d :=
    AuxNs1516.aux_sym_2026 hs h_step_35628 h_step_38176 h_step_23322
  have hG' : matrixDetLogDef x V (ht x₀ / ((2 * (n + 2) : ℕ) : ℝ)) := by
    refine h_step_6722 k (Fin 𝓛.s) _ _ f x V _ _ hle ?_
    have e1 : x ∘ f = fun i : {i // aeval (aux_sym_10132 k d x₀) (ξ i) ≠ 0} => aeval (aux_sym_10132 k d x₀) (ξ i) :=
      funext fun i => (hxf i).1
    have e2 : V.submatrix id f = Matrix.of fun b (i : {i // aeval (aux_sym_10132 k d x₀) (ξ i) ≠ 0}) =>
        ∑ l, aeval (aux_sym_10132 k d x₀) (pderiv l (ξ i)) * v b l := by
      ext b i
      simp [Matrix.submatrix_apply, (hxf i).2 b]
    rw [e1, e2]
    exact hG
  have h_step_12338 : ∀ l, ht (x l) ≤ (aux_sym_471 d : ℝ) * (d : ℝ) ^ 2 * (ht x₀ + 1) + aux_sym_471 d := by
    intro l
    obtain ⟨P, hP, hPx⟩ := hxP l
    rw [hPx]
    exact (h_step_34840 k F d x₀ hd).2 _ P hP
  have h_step_12493 : d ≤ d ^ 2 := Nat.le_self_pow two_ne_zero d
  have hcard : Fintype.card (Fin 𝓛.s ⊕ Fin r) ≤ 2 * aux_sym_471 d := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hsum := AuxNs1516.sum_le_of_card_lem_4 _ h_step_12338 hcard h_step_17493 h_step_41877 hJ1
  have aux_sym_2909 : 2 * aux_sym_471 d ≤ aux_sym_471 d ^ 3 := by
    have e : aux_sym_471 d ^ 3 = aux_sym_471 d * aux_sym_471 d * aux_sym_471 d := by ring
    rw [e]
    exact Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.mul_le_mul h_step_17493 h_step_17493))
  have hrel := h_step_54099 k (aux_sym_471 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) Q 𝓛.s r h_step_9654 c' x V A (ht x₀) (by omega)
    (AuxNs1516.aux_le_lem_1571 d n L hL) hs hr (by omega) h_step_47718
    (AuxNs1516.aux_sym_7553 h_step_19900 (AuxNs1516.aux_le_lem_4681 d L)) h_step_31185 (by rw [hc']; exact aux_sym_5952) hsum hG'
  rw [h_step_18269] at hrel
  exact hrel

end aux_sym_5167.AuxNs108
