module
public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Metric.DistSqrtNnrealLe
public import Proofs.Measure.MeasurableMeasureZmod22
public import Proofs.Prime.PrimeLogNnrealEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4150

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem dist_sum_le_of_finset_lem_3 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (aux_sym_4518 s u) (aux_sym_4518 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)

theorem zmod_exists_of_nnreal_lem (w : AuxNs1686) {sc : AuxStruct286} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3805 sc q a) {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2068 sc.τ E (aux_sym_1850 X) := by
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, hE⟩ := aux_lem_4050 (m := (P : ℕ) ^ sc.n) hX
  refine ⟨E, hE.mono ?_⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hP0 : (0 : ℝ) ≤ (P : ℕ) := by positivity
  have h_step_43576 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 (sc.aux_sym_7862 P hP).2 _
  have aux_sym_903 := J.hat
  have hτ := sc.aux_sym_3445
  rw [div_le_iff₀ hq]
  nlinarith

theorem dist_le_of_zmod_nnreal_lem_4 (w : AuxNs1686) {sc : AuxStruct286} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3805 sc q a) {R B e₁ τ₁ ε₁ : ℝ} (K : w.AuxStruct96 sc.ω q sc.n a R B e₁ τ₁ ε₁)
    {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) (hτ : sc.τ ≤ τ₁) :
    sc.ω.AuxNs6603 (sc.e + ε₁) fun P =>
      dist (w.A.auxDef_6224 P (J.Y X)) (w.A.auxDef_6224 P (K.Y X)) ≤ sc.e + e₁ := by
  refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω (J.names X hX) (K.names X hX)) le_rfl ?_
  rintro P hP ⟨h1, h2⟩
  obtain ⟨E, hE⟩ := zmod_exists_of_nnreal_lem w J hX hP
  calc dist (w.A.auxDef_6224 P (J.Y X)) (w.A.auxDef_6224 P (K.Y X))
      ≤ dist (w.A.auxDef_6224 P (J.Y X)) (w.aux_decl_194 P sc.n a E) + dist (w.A.auxDef_6224 P (K.Y X)) (w.aux_decl_194 P sc.n a E) :=
        dist_triangle_right _ _ _
    _ ≤ sc.e + e₁ := add_le_add (h1 E hE) (h2 E (hE.mono hτ))

theorem aux_le_lem_3156 {G e e₁ B Λ : ℝ} (hG : 100 ≤ G) (he0 : 0 < e) (he1 : e ≤ 1 / 100)
    (hB : B ≤ G) (he : e ≤ e₁ ^ 2) (hΛ : (G / e) ^ 20 ≤ Λ) :
    (G + B + 2000 * (G + 2) * (2 * (G + 2) / e)) / (e₁ ^ 2 / (8 * (G + 2)) * Λ) ≤ 1 / 10 := by
  set M := G / e with h_step_20107
  have hM : 10 ^ 4 ≤ M := by rw [h_step_20107, le_div_iff₀ he0]; nlinarith
  have h_step_6722 : G = M * e := by rw [h_step_20107, div_mul_cancel₀ _ he0.ne']
  have h_step_41997 : (10 : ℝ) ^ 8 ≤ M ^ 17 :=
    le_trans (by nlinarith) (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ M) (by norm_num : 2 ≤ 17))
  have aux_sym_7333 : 0 ≤ M := by linarith
  have key : 64 * 10 ^ 5 * G ^ 3 ≤ e ^ 2 * Λ := by
    have h1 : 64 * 10 ^ 5 * G ^ 3 = (M ^ 3 * e ^ 2) * (64 * 10 ^ 5 * e) := by rw [h_step_6722]; ring
    have h2 : (M ^ 3 * e ^ 2) * (64 * 10 ^ 5 * e) ≤ (M ^ 3 * e ^ 2) * M ^ 17 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h3 : (M ^ 3 * e ^ 2) * M ^ 17 = e ^ 2 * M ^ 20 := by ring
    have h4 : e ^ 2 * M ^ 20 ≤ e ^ 2 * Λ := mul_le_mul_of_nonneg_left hΛ (by positivity)
    linarith
  have hG' : 0 < G + 2 := by linarith
  have h_step_24673 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_step_25182 : 0 < e₁ ^ 2 := lt_of_lt_of_le he0 he
  have h_step_32201 : (G + 2) ^ 3 ≤ 8 * G ^ 3 := by nlinarith [sq_nonneg G, sq_nonneg (G + 2)]
  have hden : 8 * 10 ^ 5 * (G + 2) ^ 3 ≤ e * (e₁ ^ 2 * Λ) := by
    have : e * e ≤ e * e₁ ^ 2 := mul_le_mul_of_nonneg_left he he0.le
    nlinarith
  have hq : (G + 2) ^ 2 ≤ (G + 2) ^ 2 / e := le_div_self (by positivity) he0 (by linarith)
  have hnum : G + B + 2000 * (G + 2) * (2 * (G + 2) / e) ≤ 10 ^ 4 * ((G + 2) ^ 2 / e) := by
    have h1 : 2000 * (G + 2) * (2 * (G + 2) / e) = 4000 * ((G + 2) ^ 2 / e) := by ring
    nlinarith
  have hpos : 0 < e₁ ^ 2 / (8 * (G + 2)) * Λ := by positivity
  rw [div_le_iff₀ hpos]
  have hr : 10 ^ 4 * ((G + 2) ^ 2 / e) ≤ 1 / 10 * (e₁ ^ 2 / (8 * (G + 2)) * Λ) := by
    have hL : 10 ^ 4 * ((G + 2) ^ 2 / e) = 8 * 10 ^ 5 * (G + 2) ^ 3 / (80 * (G + 2) * e) := by
      first | (field_simp; ring) | field_simp
    have h_step_33797 : 1 / 10 * (e₁ ^ 2 / (8 * (G + 2)) * Λ) = e * (e₁ ^ 2 * Λ) / (80 * (G + 2) * e) := by
      first | (field_simp; ring) | field_simp
    rw [hL, h_step_33797]
    exact div_le_div_of_nonneg_right hden (by positivity)
  linarith

theorem dist_le_of_zmod_nnreal_lem_16 (w : AuxNs1686) {sc : AuxStruct286} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3805 sc q a) {R B e₁ τ₁ ε₁ : ℝ} (K : w.AuxStruct96 sc.ω q sc.n a R B e₁ τ₁ ε₁)
    {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) (hτ : sc.τ ≤ τ₁) (hR : R ≤ sc.G) (hB : B ≤ sc.G)
    (he₁ : 0 < e₁) (he : sc.e ≤ e₁ ^ 2) (h_step_41055 : e₁ ≤ 1 / 10) (hε₁ : ε₁ ≤ 1 / 4) :
    dist (J.Y X) (K.Y X) ≤ 6 * e₁ := by
  have he0 : 0 < sc.e := sc.aux_sym_1729
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have hG : 100 ≤ sc.G := hT.trans sc.aux_sym_10381
  have he1 : sc.e ≤ 1 / 100 :=
    sc.aux_sym_2272.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hK : 0 < e₁ ^ 2 / (8 * (sc.G + 2)) := by positivity
  have h_step_29987 := aux_le_lem_3156 hG he0 he1 hB he sc.fld_1990
  have hε : sc.e + ε₁ + (sc.G + B + 2000 * (sc.G + 2) * (2 * (sc.G + 2) / sc.e)) /
      (e₁ ^ 2 / (8 * (sc.G + 2)) * sc.ω.Λ) < 1 := by linarith
  have hd := w.dist_sqrt_le_lem_4 (J.approx X hX) (K.approx X hX) he0 (by linarith) (by linarith) hK sc.ω
    (dist_le_of_zmod_nnreal_lem_4 w J K hX hτ) hε
  have hsq : Real.sqrt (8 * (sc.G + 2) * (e₁ ^ 2 / (8 * (sc.G + 2)))) = e₁ := by
    rw [mul_div_cancel₀ _ (by positivity : (8 * (sc.G + 2) : ℝ) ≠ 0)]
    exact Real.sqrt_sq he₁.le
  rw [hsq] at hd
  have : e₁ ^ 2 ≤ e₁ / 10 := by nlinarith
  linarith

end aux_sym_10207.AuxNs4150
