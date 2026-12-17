import Proofs.WittVector.WittNumberFieldDerivation2
import Proofs.Polynomial.PolyMatrixFinrank3
import Proofs.NumberField.NumberFieldMvpolyMatrixEq34

noncomputable section

namespace aux_sym_4781.AuxNs6255

open NumberField Polynomial Module aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section
variable {F : Type} [Field F] [NumberField F]

def AuxNs4996 (P : (𝓞 F)[X][X]) (B : ℝ) : Prop := ∀ e : ℕ × ℕ, house ((auxDef_1910 P e : 𝓞 F) : F)
    ≤ B

private theorem AuxNs4996.aux_sym_189 {P : (𝓞 F)[X][X]} {B : ℝ} (h : AuxNs4996 P B) :
    0 ≤ B :=
  (aux_le_lem_3442 _).trans (h (0, 0))

private theorem aux_le_lem_528 {c : 𝓞 F} {B : ℝ} (n : ℕ) (h : house (c : F) ≤ B) :
    house ((c * n : 𝓞 F) : F) ≤ n * B := by
  refine (aux_le_lem_9513 _ _).trans ?_
  rw [show ((n : 𝓞 F) : F) = n by simp, aux_eq_lem_12985, mul_comm]
  gcongr

private theorem finset_sum_le_lem_34 {i A : ℕ} {B : ℝ} (hB : 0 ≤ B) (f : ℕ × ℕ → 𝓞 F)
    (h0 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, A < x.1 → f x = 0)
    (hf : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, house ((f x : 𝓞 F) : F) ≤ B) :
    house ((∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, f x : 𝓞 F) : F) ≤ (A + 1) * B := by
  rw [← Finset.sum_filter_of_ne (p := fun x => x.1 ≤ A) fun x hx h => not_lt.1 (mt (h0 x hx) h)]
  refine (card_sum_le_of_number_field_lem _ _ fun x hx => hf x (Finset.mem_filter.1 hx).1).trans ?_
  gcongr
  have : ((Finset.HasAntidiagonal.antidiagonal i).filter fun x => x.1 ≤ A).card ≤
      (Finset.range (A + 1)).card :=
    Finset.card_le_card_of_injOn Prod.fst (fun x hx => by simp_all) fun x hx y hy h => by
      simp at hx hy
      exact Prod.ext h (by omega)
  exact_mod_cast this.trans (Finset.card_range _).le

theorem AuxNs4996.mono {P : (𝓞 F)[X][X]} {B B' : ℝ} (h : AuxNs4996 P B) (hB : B ≤ B') :
    AuxNs4996 P B' :=
  fun e => (h e).trans hB

theorem AuxNs4996.add {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : AuxNs4996 P B) (hQ :
    AuxNs4996 Q C) :
    AuxNs4996 (P + Q) (B + C) := fun e => by
  rw [eq_of_poly_lem_90]
  exact (aux_sym_7307 _ _).trans (add_le_add (hP e) (hQ e))

theorem AuxNs4996.aux_sym_191 {P : (𝓞 F)[X][X]} {B : ℝ} (hP : AuxNs4996 P B) : AuxNs4996
    (-P) B := fun e => by
  rw [eq_of_poly_lem_142, aux_eq_lem_6054]
  exact hP e

theorem AuxNs4996.aux_sym_60 {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : AuxNs4996 P B) (hQ :
    AuxNs4996 Q C) :
    AuxNs4996 (P - Q) (B + C) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.aux_sym_191

theorem AuxNs4996.mul {P Q : (𝓞 F)[X][X]} {A T : ℕ} {B C : ℝ} (aux_sym_903 : AuxNs2401 A T P) (hP :
    AuxNs4996 P B)
    (hQ : AuxNs4996 Q C) : AuxNs4996 (P * Q) ((A + 1) * (T + 1) * (B * C)) := by
  rintro ⟨i, j⟩
  have hBC := mul_nonneg hP.aux_sym_189 hQ.aux_sym_189
  simp only [auxDef_1910, coeff_mul, finsetSum_coeff]
  rw [mul_assoc]
  refine finset_sum_le_lem_34 (mul_nonneg (by positivity) hBC) _
    (fun x _ hx => by simp [coeff_eq_zero_of_natDegree_lt (aux_sym_903.1.trans_lt hx)]) fun x _ => ?_
  refine finset_sum_le_lem_34 hBC _
    (fun y _ hy => by simp [coeff_eq_zero_of_natDegree_lt ((aux_sym_903.2 x.1).trans_lt hy)]) fun y _ => ?_
  exact (aux_le_lem_9513 _ _).trans
    (mul_le_mul (hP (x.1, y.1)) (hQ (x.2, y.2)) (aux_le_lem_3442 _) hP.aux_sym_189)

theorem AuxNs4996.aux_lem_224 {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (aux_sym_903 : AuxNs2401 A T P) (hP
    : AuxNs4996 P B) :
    AuxNs4996 (Polynomial.derivative P) (A * B) := by
  rintro ⟨i, j⟩
  simp only [auxDef_1910, coeff_derivative]
  rcases le_or_gt (i + 1) A with hi | hi
  · rw [← Nat.cast_succ, coeff_mul_natCast]
    exact (aux_le_lem_528 _ (hP (i + 1, j))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hP.aux_sym_189)
  · simp [coeff_eq_zero_of_natDegree_lt (aux_sym_903.1.trans_lt hi), aux_eq_zero_lem_58,
      mul_nonneg (Nat.cast_nonneg A) hP.aux_sym_189]

theorem AuxNs4996.aux_decl_487 {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (aux_sym_903 : AuxNs2401 A T P)
    (hP : AuxNs4996 P B) :
    AuxNs4996 (aux_decl_487 P) (T * B) := by
  rintro ⟨i, j⟩
  simp only [auxDef_1910, aux_sym_3529, coeff_derivative]
  rcases le_or_gt (j + 1) T with hj | hj
  · rw [← Nat.cast_succ]
    exact (aux_le_lem_528 _ (hP (i, j + 1))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hP.aux_sym_189)
  · simp [coeff_eq_zero_of_natDegree_lt ((aux_sym_903.2 i).trans_lt hj), aux_eq_zero_lem_58,
      mul_nonneg (Nat.cast_nonneg T) hP.aux_sym_189]

private theorem aux_lem_3851 (e : ℕ × ℕ) :
    AuxNs4996 (aux_decl_703 e : (𝓞 F)[X][X]) 1 := fun f => by
  rw [poly_eq_lem_68]
  split_ifs <;> simp [aux_eq_lem_3208, aux_eq_zero_lem_58]

private theorem exp_of_mvpoly_log_lem_2 {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    {Λ : ℝ} (hG : MvpolyPolyCoeffStruct2 a N G)
    (hΛ : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) :
    AuxNs4996 (mvpolyPolyAevalDef_22 G) (Real.exp Λ) := by
  classical
  rintro ⟨i, j⟩
  rw [coeff_sum_eq_of_mvpoly_lem_77, ← Finset.sum_filter]
  have hcard : ((G.coeff i).support.filter fun m => j = m 1).card ≤ 1 := by
    refine Finset.card_le_one.2 fun m hm m' hm' => ?_
    rw [Finset.mem_filter] at hm hm'
    have h := (le_of_mvpoly_coeff_lem_10 hG hm.1).2
    have h' := (le_of_mvpoly_coeff_lem_10 hG hm'.1).2
    ext k
    fin_cases k <;> simp <;> omega
  refine (card_sum_le_of_number_field_lem _ _ fun m _ => aux_sym_3276 (hΛ i m)).trans ?_
  exact mul_le_of_le_one_left (Real.exp_pos _).le (by exact_mod_cast hcard)

end

private theorem aux_le_lem_1093 {n m : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (E : ℝ) :
    4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m * E ^ 2 ≤ 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg E)
  calc 4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m
      ≤ 4 * ((n + 1) * (m + 1)) ^ 2 * (n + 1) ^ 2 * (m + 1) := by gcongr <;> linarith
    _ = 4 * ((n + 1) ^ 4 * (m + 1) ^ 3) := by ring
    _ ≤ 64 * ((n + 1) ^ 6 * (m + 1) ^ 4) := by gcongr <;> norm_num
    _ = 64 * (n + 1) ^ 6 * (m + 1) ^ 4 := by ring

private theorem aux_le_lem_4205 {n m c E : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hc : c ≤ n + 1) (hE : 1 ≤ E) :
    (n + 1) * (m + 1) * (c * E) ≤ 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  calc (n + 1) * (m + 1) * (c * E) ≤ (n + 1) * (m + 1) * ((n + 1) * E) := by gcongr
    _ = 1 * ((n + 1) ^ 2 * (m + 1) ^ 1 * E ^ 1) := by ring
    _ ≤ 64 * ((n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2) := by gcongr <;> norm_num
    _ = 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2 := by ring

section

def auxDef_5863 (a N : ℕ) : ℕ := 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4

end

theorem number_field_mvpoly_le_lem_3 :
    ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (Λ : ℝ),
      0 ≤ Λ →
      MvpolyPolyCoeffStruct2 a N aux_sym_5294 → (∀ i m, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) :
          F))) ≤ Λ) →
      (∀ i j, Real.log (max 1 (house ((polyMatrixDef_7 a N (mvpolyPolyAevalDef_22 aux_sym_5294) i j : 𝓞 F) : F)))
          ≤
        2 * Λ + Real.log (auxDef_5863 a N)) ∧
      (∀ i j, Real.log (max 1 (house ((polyMatrixDef a N (mvpolyPolyAevalDef_22 aux_sym_5294) i j :
          𝓞
        F) : F))) ≤ 2 * Λ + Real.log (auxDef_5863 a N)) := by
  intro a N F _ _ aux_sym_5294 Λ hΛ hG h_step_36023
  set E := Real.exp Λ
  set n : ℝ := (N : ℝ)
  set m : ℝ := ((a * N : ℕ) : ℝ)
  have hE : 1 ≤ E := Real.one_le_exp hΛ
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hK : (auxDef_5863 a N : ℝ) = 64 * (n + 1) ^ 6 * (m + 1) ^ 4 := by
    simp [auxDef_5863, n, m]
  have aux_sym_5417 : ∀ x : 𝓞 F, house (x : F) ≤ auxDef_5863 a N * E ^ 2 →
      Real.log (max 1 (house (x : F))) ≤ 2 * Λ + Real.log (auxDef_5863 a N) := fun x hx => by
    have hK1 : (1 : ℝ) ≤ auxDef_5863 a N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by
      simp [auxDef_5863])
    refine log_le_of_exp_lem_30 (by positivity [Real.log_nonneg hK1]) ?_
    rwa [Real.exp_add, Real.exp_log (by positivity), mul_comm, show (2 : ℝ) * Λ = (2 : ℕ) * Λ by
      norm_num, Real.exp_nat_mul]
  have aux_sym_903 := of_mvpoly_lem_100 hG
  have h_step_41509 := exp_of_mvpoly_log_lem_2 hG h_step_36023
  have hg := h_step_41509.aux_lem_224 aux_sym_903
  have ht := h_step_41509.aux_decl_487 aux_sym_903
  have h_step_11733 := aux_sym_903.aux_lem_224
  have h_step_50239 := aux_sym_903.aux_decl_487
  have hk : ∀ k, AuxNs2401 N (a * N) (aux_decl_703 (auxDef_7119 (N - 1) (a * N) k) : (𝓞 F)[X][X]) :=
    fun k => (poly_lem_171 _).mono ((aux_le_lem_6209 k).1.trans (Nat.sub_le _ _))
      (aux_le_lem_6209 k).2
  have hu := fun k => aux_lem_3851 (F := F) (auxDef_7119 (N - 1) (a * N) k)
  have aux_sym_8385 : ∀ {P : (𝓞 F)[X][X]} {c : ℝ}, c ≤ n + 1 →
      AuxNs4996 P ((n + 1) * (m + 1) * (c * E)) →
      AuxNs4996 P (auxDef_5863 a N * E ^ 2) := fun hc hP =>
    hP.mono (hK ▸ aux_le_lem_4205 hn hm hc hE)
  refine ⟨fun o c => aux_sym_5417 _ ?_, fun o c => aux_sym_5417 _ ?_⟩
  · induction c using Fin.addCases with
    | left c =>
      simp only [polyMatrixDef_7, Fin.addCases_left, polyDef_202, auxDef_413]
      have h_step_29665 := (hg.mul h_step_11733 ((hu c).aux_decl_487 (hk c))).aux_sym_60
        (ht.mul h_step_50239 ((hu c).aux_lem_224 (hk c)))
      have h_step_32629 := (hg.mul h_step_11733 (hg.aux_decl_487 h_step_11733)).aux_sym_60 (ht.mul h_step_50239 (hg.aux_lem_224 h_step_11733))
      refine ((hg.mul h_step_11733 h_step_29665).aux_sym_60 ((hu c).mul (hk c) h_step_32629)).mono ?_ _
      rw [hK]
      exact (le_of_eq (by ring)).trans (aux_le_lem_1093 hn hm E)
    | right c =>
      simp only [polyMatrixDef_7, Fin.addCases_right]
      exact aux_sym_8385 (c := 1) (by linarith)
        ((h_step_41509.mul aux_sym_903 (aux_lem_3851 _)).aux_sym_191.mono (le_of_eq (by ring))) _
  · induction c using Fin.addCases with
    | left c =>
      simp only [polyMatrixDef, Fin.addCases_left]
      exact aux_sym_8385 (c := 1) (by linarith) (((hu c).mul (hk c) h_step_41509).mono (le_of_eq (by ring))) _
    | right c =>
      simp only [polyMatrixDef, Fin.addCases_right]
      exact aux_sym_8385 (c := n) (by linarith) (((hu c).mul (hk c) hg).mono (le_of_eq (by ring))) _

end aux_sym_4781.AuxNs6255
