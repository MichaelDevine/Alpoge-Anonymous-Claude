module
public import Proofs.Measure.MeasureIntegrableIntegralLe35
public import Proofs.Matrix.MatrixSubmoduleLinearMap47
public import Proofs.Polynomial.PolyMatrixDetLt5

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1007
open aux_sym_10033 aux_sym_3844 aux_sym_10020
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_lem_443 {c : ℕ → ℕ → ℝ} (hc : ∀ s d, 0 ≤ c s d) {T s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ T)
    {S : ℝ} (hS : ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range (t + 1), c s (t + 1 - s) ≤ S) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) ≤ S := by
  by_contra! h
  set F : (Σ _ : ℕ, ℕ) → ℝ := fun q => c q.2 (q.1 + 1 - q.2)
  set f : ℕ × ℕ → (Σ _ : ℕ, ℕ) := fun p => ⟨s₀ + p.1 + p.2, s₀ + p.1⟩
  have hinj : Set.InjOn f ↑(Finset.range W ×ˢ Finset.range W) := by
    rintro ⟨a, u⟩ - ⟨a', u'⟩ - hq
    simp only [f, Sigma.mk.injEq, heq_eq_eq] at hq
    exact Prod.ext (by omega) (by omega)
  have key : ∑ p ∈ Finset.range W ×ˢ Finset.range W, c (s₀ + p.1) (p.2 + 1) ≤ S := by
    calc _ = ∑ p ∈ Finset.range W ×ˢ Finset.range W, F (f p) :=
          Finset.sum_congr rfl fun p _ => by
            simp only [F, f]
            congr 1
            omega
      _ = ∑ q ∈ (Finset.range W ×ˢ Finset.range W).image f, F q := (Finset.sum_image hinj).symm
      _ ≤ ∑ q ∈ (Finset.range T).sigma fun t => Finset.range (t + 1), F q := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => hc _ _
          intro q hq
          simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, f] at hq
          obtain ⟨⟨a, u⟩, ⟨ha, hu⟩, rfl⟩ := hq
          simp only [Finset.mem_sigma, Finset.mem_range]
          omega
      _ ≤ S := by rw [Finset.sum_sigma]; exact hS
  have aux_sym_8036 : (Finset.range W ×ˢ Finset.range W).Nonempty := ⟨(0, 0), by simp [hW]⟩
  have lt := Finset.sum_lt_sum_of_nonempty aux_sym_8036 (f := fun _ => S)
    (g := fun p => (W : ℝ) ^ 2 * c (s₀ + p.1) (p.2 + 1)) fun p hp => by
      simp only [Finset.mem_product, Finset.mem_range] at hp
      exact h _ hp.1 _ hp.2
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul] at lt
  have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ (W : ℝ) ^ 2)
  push_cast at lt
  nlinarith

structure aux_sym_6093 (M : aux_sym_3844.{0} K) where
  x₀ : M.F
  x' : M.F
  x₁ : M.F
  R : ℕ
  aux_sym_5521 : AuxNs2652 x₀ R
  aux_sym_3811 : AuxNs2652 x' R
  aux_sym_2670 : AuxNs2652 x₁ R
  compl : ∀ m : ℤ, IsCompl (x₀.step m) (x'.step (1 - m))

namespace aux_sym_6093
variable (T : aux_sym_6093 M)

def aux_decl_114 (K : Type) [Field K] : Fin 3 → Matrix (Fin 2) (Fin 2) K := ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

theorem det_lem_35 (v : Fin 3) : (aux_decl_114 K v).det ≠ 0 := by
  fin_cases v <;> simp [aux_decl_114, Matrix.det_fin_two]

theorem aux_ne_lem_57 : Pairwise fun v w => aux_decl_114 K v 0 0 * aux_decl_114 K w 0 1 ≠ aux_decl_114 K v 0 1 * aux_decl_114 K w 0 0 := by
  intro v w hvw
  fin_cases v <;> fin_cases w <;> simp [aux_decl_114] at hvw ⊢

theorem aux_lem_23955 (v : Fin 3) : AuxNs2652 (![T.x₀, T.x', T.x₁] v) T.R := by
  fin_cases v
  exacts [T.aux_sym_5521, T.aux_sym_3811, T.aux_sym_2670]

def aux_decl_135 : AuxStruct29 M 3 := ⟨aux_decl_114 K, det_lem_35, aux_ne_lem_57, ![T.x₀, T.x', T.x₁], fun _ => T.R, T.aux_lem_23955⟩
def A (i : ℕ) : M.Sub Unit := T.x₀.step (T.R - i)
def A' (i : ℕ) : M.Sub Unit := T.x'.step (T.R - i)
def P (l : ℤ) : M.Sub Unit := T.x₁.step l

theorem aux_lem_29977 : Monotone T.A := fun _ _ h => T.x₀.anti (sub_le_sub_left (Nat.cast_le.2 h) _)
theorem aux_mono_lem_21 : Monotone T.A' := fun _ _ h => T.x'.anti (sub_le_sub_left (Nat.cast_le.2 h) _)
theorem aux_eq_lem_14469 : T.aux_decl_135.aux_sym_5734 = 3 * T.R := by
  simp [AuxStruct29.aux_sym_5734, aux_decl_135]

theorem aux_eq_lem_16040 {e i : ℕ} (he : e ≤ 2 * T.R) (hi : i < e) : T.A i ⊓ T.A' (e - 1 - i) = ⊥ := by
  have h := T.compl ((T.R : ℤ) - i)
  push_cast at h
  have hx : (((e - 1 - i : ℕ) : ℝ)) + i + 1 ≤ 2 * T.R := by
    exact_mod_cast (by omega : e - 1 - i + i + 1 ≤ 2 * T.R)
  refine eq_bot_iff.2 (le_trans (inf_le_inf_left _ (T.x'.anti ?_)) h.inf_eq_bot.le)
  linarith

theorem aux_eq_zero_lem_1298 : T.x₀.aux_sym_181 + T.x'.aux_sym_181 = 0 := by
  have h : T.x₀.aux_sym_9799 T.x' := aux_sym_6440.aux_lem_25392 dense_irrational fun a ha => by
    have hf : (⌊a⌋ : ℝ) < a := lt_of_le_of_ne (Int.floor_le a) (ha.ne_int ⌊a⌋).symm
    have hc : ⌈a⌉ = ⌊a⌋ + 1 :=
      Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith [Int.lt_floor_add_one a]⟩
    have := T.compl ⌈a⌉
    rw [T.aux_sym_5521.1 a, T.aux_sym_3811.1 (-a), Int.ceil_neg]
    rw [hc] at this ⊢
    convert this using 3
    push_cast; ring
  rw [h.aux_sym_181]
  ring

theorem aux_eq_lem_7281 (e : ℕ) (y : Fin e → M.W) (i : Fin e) : aux_sym_47 M.W (matrixDef_277 (aux_decl_114 K 1) e) y i = y i.rev := by
  rw [aux_sym_9294, Finset.sum_eq_single i.rev]
  · have : e - 1 - (e - (i + 1)) = (i : ℕ) := by omega
    simp [matrixDef_277, aux_decl_114, polyMatrixDef_9, coeff_X_pow, Fin.val_rev, this]
  · intro j _ hj
    have : (i : ℕ) ≠ e - 1 - j := fun h' => hj (Fin.ext (by rw [Fin.val_rev]; omega))
    simp [matrixDef_277, aux_decl_114, polyMatrixDef_9, coeff_X_pow, this]
  · simp

theorem aux_eq_lem_8727 (e : ℕ) : aux_sym_8814 K e * matrixDef_277 (aux_decl_114 K 2) e = 1 := by
  ext j k
  have hp : ((X - C (1 : K)) ^ (k : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    exact k.2
  have key : ∑ i : Fin e, (((i : ℕ).choose j : ℕ) : K) * ((X - C (1 : K)) ^ (k : ℕ)).coeff i =
      (taylor 1 ((X - C (1 : K)) ^ (k : ℕ))).coeff j := by
    rw [taylor_coeff, hasseDeriv_apply, sum_over_range' _ (fun n => by simp) e hp, eval_finsetSum,
      ← Fin.sum_univ_eq_sum_range]
    simp
  rw [Matrix.mul_apply, Matrix.one_apply]
  convert key using 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [aux_sym_8814, matrixDef_277, aux_decl_114, polyMatrixDef_9, sub_eq_add_neg]
  · simp [taylor_apply, sub_comp, coeff_X_pow, Fin.val_inj]

theorem aux_le_lem_6304 (e : ℕ) : T.aux_decl_135.aux_decl_973 e ≤ aux_sym_4509 T.A T.A' T.P e T.R := by
  have aux_sym_6589 : ∀ v, T.aux_decl_135.aux_decl_973 e ≤ (aux_sym_3244 fun j : Fin e => (![T.x₀, T.x', T.x₁] v).step (T.R - (j : ℕ))).map
      (matrixDef_277 (aux_decl_114 K v) e) := fun v => iInf_le _ v
  have h0 : matrixDef_277 (aux_decl_114 K 0) e = 1 := by
    ext i j
    simp [matrixDef_277, aux_decl_114, polyMatrixDef_9, Matrix.one_apply, coeff_X_pow, Fin.val_inj]
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro f hf
  obtain ⟨y₀, h₀, e₀⟩ := AuxStruct26.Sub.aux_sym_206.1 (AuxStruct26.Sub.aux_iff_lem_16.1 (aux_sym_6589 0) hf)
  obtain ⟨y₁, h₁, e₁⟩ := AuxStruct26.Sub.aux_sym_206.1 (AuxStruct26.Sub.aux_iff_lem_16.1 (aux_sym_6589 1) hf)
  obtain ⟨y₂, h₂, e₂⟩ := AuxStruct26.Sub.aux_sym_206.1 (AuxStruct26.Sub.aux_iff_lem_16.1 (aux_sym_6589 2) hf)
  rw [h0, aux_sym_324] at e₀
  subst e₀
  refine AuxStruct26.Sub.aux_iff_lem_49.2 ⟨(aux_iff_lem_857 _ _).2 fun i => AuxStruct26.Sub.aux_iff_lem_49.2 ⟨(aux_iff_lem_857 _ _).1 h₀ i, ?_⟩,
    AuxStruct26.Sub.iff_of_matrix_lem.2 ?_⟩
  · have h := (aux_iff_lem_857 _ _).1 h₁ i.rev
    have hr : ((i.rev : ℕ)) = e - 1 - i := by rw [Fin.val_rev]; omega
    rw [hr] at h
    rw [← e₁, aux_eq_lem_7281]
    exact h
  · rw [← e₂, ← aux_sym_10662, aux_eq_lem_8727, aux_sym_324]
    refine (aux_iff_lem_857 _ _).2 fun j => ?_
    have h := (aux_iff_lem_857 _ _).1 h₂ j
    show _ ∈ (T.x₁.step (((T.R : ℤ) - ((j : ℕ) : ℤ) : ℤ) : ℝ)).1
    push_cast
    exact h

def aux_sym_139 (s d : ℕ) : ℝ := aux_sym_6360 (T.P (T.R - s)) - aux_sym_6360 (Val T.A T.A' T.P (2 * T.R + d) (T.R - s))

theorem aux_le_lem_7000 (s d : ℕ) : 0 ≤ T.aux_sym_139 s d := sub_nonneg.2 (aux_le_lem_1915 (aux_le_lem_6411 _ _))

def aux_sym_7622 (e : ℕ) : ℝ := ∑ j ∈ Finset.range e, aux_sym_6360 (T.x₁.step ((3 * T.R : ℕ) - j)) - aux_sym_6360 (T.aux_decl_135.aux_decl_973 e)

theorem aux_le_lem_3432 {e : ℕ} (he : e ≤ 2 * T.R) : 0 ≤ T.aux_sym_7622 e := by
  have h0 : T.aux_decl_135.aux_decl_973 e = ⊥ :=
    eq_bot_iff.2 ((T.aux_le_lem_6304 e).trans (aux_eq_lem_8573 (fun i hi => T.aux_eq_lem_16040 he hi) _).le)
  rw [aux_sym_7622, h0, aux_eq_zero_lem_1398, sub_zero]
  exact Finset.sum_nonneg fun _ _ => aux_le_lem_9167 _

theorem sum_le_lem_211 (t : ℕ) : ∑ s ∈ Finset.range t, T.aux_sym_139 s (t - s) ≤ T.aux_sym_7622 (2 * T.R + t) := by
  have hS := finset_sum_le_lem_97 T.aux_lem_29977 T.aux_mono_lem_21 (P := T.P) (e := 2 * T.R)
    (fun i hi => T.aux_eq_lem_16040 le_rfl hi) t (T.R : ℤ)
  have hG := aux_le_lem_1915 (T.aux_le_lem_6304 (2 * T.R + t))
  have hP : ∑ s ∈ Finset.range t, aux_sym_6360 (T.P (T.R - s)) ≤
      ∑ j ∈ Finset.range (2 * T.R + t), aux_sym_6360 (T.x₁.step ((3 * T.R : ℕ) - j)) := by
    rw [Finset.sum_range_add]
    refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => aux_le_lem_9167 _)
      (Finset.sum_le_sum fun s _ => le_of_eq ?_)
    simp only [P]
    congr 2
    push_cast
    ring
  simp only [aux_sym_139, aux_sym_7622, Finset.sum_sub_distrib]
  linarith

variable [Infinite K]

theorem finset_sum_mem_lem_79 {z : M.F} {ρ : ℕ} (hz : AuxNs2652 z ρ) :
    ∑ e ∈ Finset.range (2 * ρ), ∑ j ∈ Finset.range (e + 1), aux_sym_6360 (z.step (ρ - j)) =
      (aux_sym_2804 z ^ 2 + (2 * ρ + 1) * z.aux_sym_181 + ρ * (ρ + 1) * M.aux_sym_127) / 2 := by
  let D : AuxStruct29 M 1 := ⟨fun _ => 1, fun _ => by simp, fun v w h => (h (Subsingleton.elim v w)).elim,
    fun _ => z, fun _ => ρ, fun _ => hz⟩
  have hq : ((1 : K), (0 : K)) ≠ 0 := by simp
  have hR : D.aux_sym_5734 = ρ := by simp [AuxStruct29.aux_sym_5734, D]
  have h2 : ∀ e, aux_sym_6360 (D.aux_decl_973 e) = ∑ j ∈ Finset.range e, aux_sym_6360 (z.step (ρ - j)) := fun e => by
    rw [D.finset_sum_eq_lem_157 hq, aux_eq_lem_13103 D _ hq, hR]
  calc _ = ∑ e ∈ Finset.range (2 * D.aux_sym_5734), aux_sym_6360 (D.aux_decl_973 (e + 1)) := by
        rw [hR]
        exact Finset.sum_congr rfl fun e _ => (h2 (e + 1)).symm
    _ = _ := by
      rw [D.finset_sum_mem_lem_51 hq, aux_eq_lem_13103 D _ hq, hR]
      simp [D]

theorem finset_sum_eq_lem_4 {q : K × K} (hq : q ≠ 0) :
    ∑ e ∈ Finset.range (2 * (3 * T.R)), T.aux_sym_7622 (e + 1) = (aux_sym_2804 T.x₁ ^ 2 - aux_sym_2804 (T.aux_decl_135.aux_sym_228.aux_sym_347 q) ^ 2) / 2 := by
  have h1 := finset_sum_mem_lem_79 (T.aux_sym_2670.mono (by omega : T.R ≤ 3 * T.R))
  have h2 := T.aux_decl_135.finset_sum_mem_lem_51 hq
  rw [T.aux_eq_lem_14469] at h2
  have hm : ∑ v, (T.aux_decl_135.z v).aux_sym_181 = T.x₁.aux_sym_181 := by
    rw [Fin.sum_univ_three]
    show T.x₀.aux_sym_181 + T.x'.aux_sym_181 + T.x₁.aux_sym_181 = _
    linarith [T.aux_eq_zero_lem_1298]
  simp only [aux_sym_7622, Finset.sum_sub_distrib]
  rw [h1, h2, hm]
  push_cast
  ring

theorem aux_lem_20820 {q : K × K} (hq : q ≠ 0) {s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ 4 * T.R) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * T.aux_sym_139 (s₀ + a) (u + 1) ≤ (aux_sym_2804 T.x₁ ^ 2 - aux_sym_2804 (T.aux_decl_135.aux_sym_228.aux_sym_347 q) ^ 2) / 2 := by
  refine aux_lem_443 T.aux_le_lem_7000 hW hT ?_
  rw [← T.finset_sum_eq_lem_4 hq, show 2 * (3 * T.R) = 2 * T.R + 4 * T.R by ring, Finset.sum_range_add]
  refine le_add_of_nonneg_of_le
    (Finset.sum_nonneg fun e he => T.aux_le_lem_3432 (by
      simp only [Finset.mem_range] at he
      omega))
    (Finset.sum_le_sum fun t _ => ?_)
  exact (T.sum_le_lem_211 (t + 1)).trans_eq (by rw [add_assoc])

end aux_sym_6093
end aux_sym_4249.aux_sym_1256.AuxNs1007
