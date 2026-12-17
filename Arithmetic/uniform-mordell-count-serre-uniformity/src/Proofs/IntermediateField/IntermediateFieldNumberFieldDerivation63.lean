module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly76

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255.AuxNs2153
open AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {G : ℕ → ℕ}

lemma aux_lem_21971 {t y : K} {g g' : ℕ} {H H' : ℝ} {f : K} (hf : aux_sym_96 F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : aux_sym_96 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_14542, h_step_17840, h_step_4549, he⟩ := hf
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_step_14542.trans hg,
    fun i j => (h_step_17840 i j).trans hH, fun j => (h_step_4549 j).trans hH, he⟩

lemma aux_le_lem_7110 : ht (0 : F) ≤ 0 := by
  simpa using log_card_le_of_finset_lem_26 (∅ : Finset ℕ) (fun _ => (0 : F))

lemma log_card_le_of_finset_lem_20 {ι : Type*} (s : Finset ι) (x : ι → F) {M : ℝ}
    (hx : ∀ i ∈ s, ht (x i) ≤ M) : ht (∑ i ∈ s, x i) ≤ Real.log s.card + s.card * M := by
  refine (log_card_le_of_finset_lem_26 s x).trans ?_
  have := Finset.sum_le_card_nsmul s (fun i => ht (x i)) M hx
  simp only [nsmul_eq_mul] at this
  linarith

lemma aux_le_lem_8534 (g : ℕ) :
    2 * (2 * g + 1) ^ 2 ≤ (g + 2) ^ (g + 2) ∧ 4 * (2 * g + 1) ≤ (g + 2) ^ (g + 2) := by
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g <;> norm_num
  · have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have e : (g + 2) ^ 4 = (g + 2) ^ 2 * (g + 2) ^ 2 := by ring
    have h_step_17156 : 16 ≤ (g + 2) ^ 2 := by nlinarith
    constructor <;> nlinarith

lemma log_le_lem_587 (g : ℕ) :
    0 ≤ Real.log (2 * g + 1) ∧ Real.log (2 * g + 1) ≤ 2 * g := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * g + 1 by positivity)
  linarith

lemma log_coeff_le_of_poly_lem_3 {p q : F[X]} {d : ℕ} {h k : ℝ} (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) (hph : ∀ j, ht (p.coeff j) ≤ h) (h_step_19629 : ∀ j, ht (q.coeff j) ≤ k)
    (h0 : 0 ≤ h) (aux_sym_5270 : 0 ≤ k) (j : ℕ) :
    ht ((p * q).coeff j) ≤ Real.log (2 * d + 1) + (2 * d + 1) * (h + k) := by
  obtain ⟨h_step_14704, -⟩ := log_le_lem_587 d
  have hR : 0 ≤ Real.log (2 * d + 1) + (2 * d + 1) * (h + k) := by positivity
  by_cases hj : j ≤ 2 * d
  · rw [coeff_mul]
    refine (log_card_le_of_finset_lem_20 _ _ (M := h + k) fun x _ =>
      (aux_le_lem_773 _ _).trans (add_le_add (hph _) (h_step_19629 _))).trans ?_
    rw [Finset.Nat.card_antidiagonal]
    have hc : ((j + 1 : ℕ) : ℝ) ≤ 2 * d + 1 := by exact_mod_cast (by omega : j + 1 ≤ 2 * d + 1)
    exact add_le_add (Real.log_le_log (by positivity) hc)
      (mul_le_mul_of_nonneg_right hc (by linarith))
  · rw [coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_mul_le.trans (add_le_add hp hq)) (by omega))]
    exact aux_le_lem_7110.trans hR

lemma aux_lem_10383 (hG : aux_sym_8606 G) {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) {a b : K}
    (ha : aux_sym_96 F t y g H a) (hb : aux_sym_96 F t y g H b) : aux_sym_96 F t y (G g) (G g * (1 + H)) (a + b) := by
  obtain ⟨A₁, B₁, hB₁, hA₁, h_step_46594, h_step_19145, h_step_43935, he₁⟩ := ha
  obtain ⟨A₂, B₂, hB₂, hA₂, h_step_32961, h_step_16408, h_step_45470, he₂⟩ := hb
  obtain ⟨h_step_14704, hL⟩ := log_le_lem_587 g
  obtain ⟨s1, s2⟩ := aux_le_lem_8534 g
  have h_step_2695 := hG.2 g
  have aux_sym_8921 : 2 * g ≤ G g := by nlinarith
  have hβ : (4 * (2 * g + 1) : ℝ) ≤ G g := by exact_mod_cast s2.trans h_step_2695
  have h_step_11388 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine ⟨A₁ * C B₂ + A₂ * C B₁, B₁ * B₂, mul_ne_zero hB₁ hB₂, ⟨?_, fun i => ?_⟩, ?_,
    fun i j => ?_, fun j => ?_, ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by rw [natDegree_C, add_zero]; exact hA₁.1.trans (by omega))
    · exact natDegree_mul_le.trans (by rw [natDegree_C, add_zero]; exact hA₂.1.trans (by omega))
  · rw [coeff_add, coeff_mul_C, coeff_mul_C]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by have := hA₁.2 i; omega)
    · exact natDegree_mul_le.trans (by have := hA₂.2 i; omega)
  · exact natDegree_mul_le.trans (by omega)
  · rw [coeff_add, coeff_mul_C, coeff_mul_C, coeff_add]
    refine (aux_le_lem_5666 _ _).trans ?_
    have h1 := log_coeff_le_of_poly_lem_3 (hA₁.2 i) h_step_32961 (h_step_19145 i) h_step_45470 hH hH j
    have h2 := log_coeff_le_of_poly_lem_3 (hA₂.2 i) h_step_46594 (h_step_16408 i) h_step_43935 hH hH j
    nlinarith
  · have h1 := log_coeff_le_of_poly_lem_3 h_step_46594 h_step_32961 h_step_43935 h_step_45470 hH hH j
    nlinarith
  · rw [eval₂_add, eval₂_mul, eval₂_mul, ← he₁, ← he₂, eval₂_C, eval₂_C]
    simp only [map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring

lemma log_coeff_le_of_poly_lem_2 {A₁ A₂ : F[X][X]} {g : ℕ} {H : ℝ} (hA₁ : auxDef_682 A₁ g)
    (hA₂ : auxDef_682 A₂ g) (h_step_19145 : ∀ i j, ht ((A₁.coeff i).coeff j) ≤ H)
    (h_step_16408 : ∀ i j, ht ((A₂.coeff i).coeff j) ≤ H) (hH : 0 ≤ H) (i j : ℕ) :
    ht (((A₁ * A₂).coeff i).coeff j) ≤
      Real.log (2 * g + 1) + (2 * g + 1) * (Real.log (2 * g + 1) + (2 * g + 1) * (H + H)) := by
  obtain ⟨h_step_14704, -⟩ := log_le_lem_587 g
  have hR : 0 ≤ Real.log (2 * g + 1) + (2 * g + 1) * (H + H) := by positivity
  by_cases hi : i ≤ 2 * g
  · have h_step_12338 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i,
        ht ((A₁.coeff x.1 * A₂.coeff x.2).coeff j) ≤
          Real.log (2 * g + 1) + (2 * g + 1) * (H + H) := fun x _ =>
      log_coeff_le_of_poly_lem_3 (hA₁.2 x.1) (hA₂.2 x.2) (h_step_19145 x.1) (h_step_16408 x.2) hH hH j
    have hs := log_card_le_of_finset_lem_20 _ _ h_step_12338
    rw [coeff_mul, finsetSum_coeff]
    refine hs.trans ?_
    rw [Finset.Nat.card_antidiagonal]
    have hc : ((i + 1 : ℕ) : ℝ) ≤ 2 * g + 1 := by exact_mod_cast (by omega : i + 1 ≤ 2 * g + 1)
    exact add_le_add (Real.log_le_log (by positivity) hc) (mul_le_mul_of_nonneg_right hc hR)
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_mul_le.trans
      (add_le_add hA₁.1 hA₂.1)) (by omega)), coeff_zero]
    refine aux_le_lem_7110.trans ?_
    positivity

lemma aux_lem_18978 (hG : aux_sym_8606 G) {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) {a b : K}
    (ha : aux_sym_96 F t y g H a) (hb : aux_sym_96 F t y g H b) : aux_sym_96 F t y (G g) (G g * (1 + H)) (a * b) := by
  obtain ⟨A₁, B₁, hB₁, hA₁, h_step_46594, h_step_19145, h_step_43935, he₁⟩ := ha
  obtain ⟨A₂, B₂, hB₂, hA₂, h_step_32961, h_step_16408, h_step_45470, he₂⟩ := hb
  obtain ⟨h_step_14704, hL⟩ := log_le_lem_587 g
  obtain ⟨s1, s2⟩ := aux_le_lem_8534 g
  have h_step_2695 := hG.2 g
  have aux_sym_8921 : 2 * g ≤ G g := by nlinarith
  have hβ : (2 * (2 * g + 1) ^ 2 : ℝ) ≤ G g := by exact_mod_cast s1.trans h_step_2695
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have p1 := mul_le_mul_of_nonneg_right hβ hH
  have p2 : (2 * g + 1) * Real.log (2 * g + 1) ≤ (2 * g + 1) * (2 * g) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  refine ⟨A₁ * A₂, B₁ * B₂, mul_ne_zero hB₁ hB₂, ⟨?_, fun i => ?_⟩, ?_,
    fun i j => ?_, fun j => ?_, ?_⟩
  · exact natDegree_mul_le.trans (by have := hA₁.1; have := hA₂.1; omega)
  · rw [coeff_mul]
    refine natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans ?_
    have := hA₁.2 x.1; have := hA₂.2 x.2; omega
  · exact natDegree_mul_le.trans (by omega)
  · refine (log_coeff_le_of_poly_lem_2 hA₁ hA₂ h_step_19145 h_step_16408 hH i j).trans ?_
    have e : (2 * (g : ℝ) + 1) * (Real.log (2 * g + 1) + (2 * g + 1) * (H + H)) =
        (2 * g + 1) * Real.log (2 * g + 1) + 2 * (2 * g + 1) ^ 2 * H := by ring
    rw [e]
    nlinarith
  · have h1 := log_coeff_le_of_poly_lem_3 h_step_46594 h_step_32961 h_step_43935 h_step_45470 hH hH j
    have aux_sym_1323 : (2 * g + 1 : ℝ) ≤ (2 * g + 1) ^ 2 := by nlinarith
    have aux_sym_1492 : (2 * g + 1 : ℝ) * (H + H) ≤ 2 * (2 * g + 1) ^ 2 * H := by nlinarith
    nlinarith
  · rw [eval₂_mul, ← he₁, ← he₂]
    simp only [map_mul]
    ring

lemma of_poly_coeff_lem_14 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {B : F[X]} {V : F[X][X]}
    {g c : ℕ} {H : ℝ} (hH : 0 ≤ H) (aux_sym_8786 : g ≤ c) (h_step_14542 : B.natDegree ≤ g)
    (h_step_4549 : ∀ j, ht (B.coeff j) ≤ H) (hV : AuxNs5898 V c (c * (1 + H))) :
    AuxNs5898 (C B * V) (G c) (G c * (1 + H)) := by
  have aux_sym_5406 : (2 * c + 1) * (c + 2) ≤ G c := by
    refine le_trans ?_ (hG.2 c)
    have h1 : 2 * c + 1 ≤ (c + 2) ^ (c + 1) := by
      rcases c with _ | c
      · simp
      · have : (c + 1 + 2) ^ 2 ≤ (c + 1 + 2) ^ (c + 1 + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
    calc (2 * c + 1) * (c + 2) ≤ (c + 2) ^ (c + 1) * (c + 2) := Nat.mul_le_mul_right _ h1
      _ = (c + 2) ^ (c + 2) := by ring
  have aux_sym_4071 : 2 * c ≤ G c := le_trans (by nlinarith) aux_sym_5406
  refine ⟨⟨?_, fun i => ?_⟩, fun i j => ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hV.1.1.trans (by omega))
  · rw [coeff_C_mul]
    exact (natDegree_mul_le).trans (by have := hV.1.2 i; omega)
  · rw [coeff_C_mul]
    have h_step_41509 : (0 : ℝ) ≤ G c * (1 + H) := by positivity
    by_cases hj : g + c < j
    · rw [coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_mul_le) (by have := hV.1.2 i; omega))]
      have := aux_le_lem_4581 (F := F) 0
      simp only [Nat.cast_zero, Real.log_zero] at this
      linarith
    · replace hj := not_lt.mp hj
      rw [coeff_mul]
      refine (log_card_le_of_finset_lem_26 _ _).trans ?_
      have h_step_12338 : ∀ x : ℕ × ℕ,
          ht (B.coeff x.1 * (V.coeff i).coeff x.2) ≤ H + c * (1 + H) := fun x =>
        (aux_le_lem_773 _ _).trans (add_le_add (h_step_4549 _) (hV.2 _ _))
      refine (add_le_add le_rfl (Finset.sum_le_sum fun x _ => h_step_12338 x)).trans ?_
      rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
      have hj1 : ((j + 1 : ℕ) : ℝ) ≤ 2 * c + 1 := by exact_mod_cast (by omega : j + 1 ≤ 2 * c + 1)
      have aux_sym_5417 : Real.log ((j + 1 : ℕ) : ℝ) ≤ (j + 1 : ℕ) := by
        have := Real.log_le_sub_one_of_pos (x := ((j + 1 : ℕ) : ℝ)) (by positivity)
        linarith
      have h_step_47963 : ((2 * c + 1 : ℕ) : ℝ) * ((c + 2 : ℕ) : ℝ) ≤ G c := by exact_mod_cast aux_sym_5406
      push_cast at h_step_47963 hj1 aux_sym_5417 ⊢
      have hc : (0 : ℝ) ≤ c := by positivity
      have e1 : Real.log (↑j + 1) + (↑j + 1) * (H + ↑c * (1 + H)) ≤
          (↑j + 1) * ((1 + c) * (1 + H)) := by nlinarith
      have e2 : (↑j + 1) * ((1 + (c : ℝ)) * (1 + H)) ≤ (2 * c + 1) * (c + 2) * (1 + H) := by
        have : (1 + (c : ℝ)) ≤ c + 2 := by linarith
        have h_step_21721 : (0 : ℝ) ≤ 1 + H := by linarith
        calc (↑j + 1) * ((1 + (c : ℝ)) * (1 + H)) ≤ (2 * c + 1) * ((c + 2) * (1 + H)) := by
              apply mul_le_mul hj1 (mul_le_mul_of_nonneg_right this h_step_21721) (by positivity)
                (by positivity)
          _ = (2 * c + 1) * (c + 2) * (1 + H) := by ring
      have aux_sym_7858 : (2 * (c : ℝ) + 1) * (c + 2) * (1 + H) ≤ G c * (1 + H) :=
        mul_le_mul_of_nonneg_right h_step_47963 (by linarith)
      linarith

lemma aux_lem_8840 (hG : aux_sym_8606 G) {P : F[X][X]} {t y : K} {g : ℕ} {H : ℝ} (hM : AuxNs6188 P t y)
    (hP : auxDef_682 P g) (h_step_31056 : aux_decl_136 P ≤ H) {a : K} (ha : aux_sym_96 F t y g H a) :
    aux_sym_96 F t y (G^[4] g) (G^[4] g * (1 + H)) a⁻¹ := by
  have hH : 0 ≤ H := (coeff_le_of_poly_lem_8 P 0 0).1.trans h_step_31056
  have hc0 : (0 : ℝ) ≤ G^[4] g * (1 + H) := by positivity
  have hz : ht (0 : F) ≤ 0 := by
    have := aux_le_lem_4581 (F := F) 0
    simpa using this
  have ho : ht (1 : F) ≤ 0 := by
    have := aux_le_lem_4581 (F := F) 1
    simpa using this
  have mono : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j hij =>
    (aux_lem_6251 G hG).2.2.2.1 i j g g hij le_rfl
  obtain ⟨A, B, hB, hA, h_step_14542, h_step_17840, h_step_4549, he⟩ := ha
  by_cases ha0 : a = 0
  · subst ha0
    refine ⟨0, 1, one_ne_zero, ⟨by simp, fun i => by simp⟩, by simp, fun i j => ?_, fun j => ?_,
      by simp⟩
    · simpa using hz.trans hc0
    · rw [coeff_one]
      split_ifs
      · exact ho.trans hc0
      · exact hz.trans hc0
  · have hBt : aeval t B ≠ 0 := fun h => hM.transcendental ⟨B, hB, h⟩
    have h_step_37854 : auxDef_8561 t y A ≠ 0 := by
      rw [auxDef_8561, ← he]
      exact mul_ne_zero hBt ha0
    have hPs : AuxNs5898 P g H := ⟨hP, fun i j => (coeff_le_of_poly_lem_8 P i j).2.trans h_step_31056⟩
    have hAs : AuxNs5898 A g H := ⟨hA, h_step_17840⟩
    obtain ⟨V, R, hR, hV, aux_sym_8794, h_step_17920⟩ := AuxNs209 hG hM hPs hAs hH h_step_37854
    have aux_sym_4030 : G^[4] g = G (G^[3] g) := Function.iterate_succ_apply' G 3 g
    have key := of_poly_coeff_lem_14 hG hH (mono 0 3 (by norm_num)) h_step_14542 h_step_4549 hV
    rw [← aux_sym_4030] at key
    have h_step_29834 : R.natDegree ≤ G^[3] g := by simpa using aux_sym_8794.1.2 0
    have h_step_2251 : ((G^[3] g : ℕ) : ℝ) * (1 + H) ≤ G^[4] g * (1 + H) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast mono 3 4 (by norm_num)) (by linarith)
    refine ⟨C B * V, R, hR, key.1, h_step_29834.trans (mono 3 4 (by norm_num)), key.2,
      fun j => ?_, ?_⟩
    · have := aux_sym_8794.2 0 j
      simp only [coeff_C_zero] at this
      exact this.trans h_step_2251
    · have h_step_40559 : auxDef_8561 t y V * (aeval t B * a) = aeval t R := by rw [he]; exact h_step_17920
      rw [eval₂_mul, eval₂_C]
      change aeval t R * a⁻¹ = aeval t B * auxDef_8561 t y V
      rw [← h_step_40559]
      field_simp

def polySumDef_14 (A : F[X][X]) : F[X][X] := A.sum fun n c => monomial n (derivative c)

omit [NumberField F] in
lemma eq_of_poly_lem_78 (A B : F[X][X]) :
    polySumDef_14 (A + B) = polySumDef_14 A + polySumDef_14 B := by
  unfold polySumDef_14
  exact Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp)

omit [NumberField F] in
lemma eq_of_poly_lem_73 (n : ℕ) (c : F[X]) :
    polySumDef_14 (monomial n c) = monomial n (derivative c) := by
  unfold polySumDef_14
  exact Polynomial.sum_monomial_index _ _ (by simp)

omit [NumberField F] in
lemma coeff_eq_of_poly_lem_32 (A : F[X][X]) (i : ℕ) :
    (polySumDef_14 A).coeff i = derivative (A.coeff i) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [eq_of_poly_lem_78, coeff_add, hp, hq, coeff_add, derivative_add]
  | monomial n c =>
    rw [eq_of_poly_lem_73, coeff_monomial, coeff_monomial]
    split_ifs <;> simp

omit [NumberField F] in
lemma of_derivation_poly_lem_6 {D : Derivation F K K} {t y : K} (hD : D t = 1) (A : F[X][X]) :
    D (auxDef_8561 t y A) =
      auxDef_8561 t y (polySumDef_14 A) + auxDef_8561 t y (derivative A) * D y := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [auxDef_8561, eval₂_add, map_add, eq_of_poly_lem_78] at hp hq ⊢
    rw [hp, hq]; ring
  | monomial n c =>
    simp only [auxDef_8561, eq_of_poly_lem_73, derivative_monomial, eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Derivation.map_aeval, hD, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

omit [NumberField F] in
lemma eq_of_derivation_poly_lem_10 {P : F[X][X]} {D : Derivation F K K} {t y : K}
    (hM : AuxNs6188 P t y) (hD : D t = 1) :
    D y * auxDef_8561 t y (derivative P) = -auxDef_8561 t y (polySumDef_14 P) := by
  have h0 : auxDef_8561 t y P = 0 := hM.root
  have := of_derivation_poly_lem_6 (D := D) (y := y) hD P
  rw [h0, map_zero] at this
  linear_combination -this

lemma aux_eq_zero_lem_445 : ht (0 : F) = 0 := by
  simp [aux_sym_4157.ht]

lemma log_le_lem_533 {c : F} {i d : ℕ} {h : ℝ} (hc : ht c ≤ h) (h0 : 0 ≤ h)
    (hcz : d < i + 1 → c = 0) : ht (c * ((i : F) + 1)) ≤ Real.log (d + 1) + h := by
  by_cases hi : i + 1 ≤ d
  · have h1 : ht ((i : F) + 1) ≤ Real.log ((i : ℝ) + 1) := by
      have := aux_le_lem_4581 (F := F) (i + 1); push_cast at this; exact this
    have hl : Real.log ((i : ℝ) + 1) ≤ Real.log ((d : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : i + 1 ≤ d + 1))
    linarith [aux_le_lem_773 c ((i : F) + 1)]
  · rw [hcz (by omega), zero_mul, aux_eq_zero_lem_445]
    have : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
    linarith

lemma log_of_poly_lem_2 {X : F[X][X]} {d : ℕ} {h : ℝ} (hX : AuxNs5898 X d h) (h0 : 0 ≤ h) :
    AuxNs5898 (derivative X) d (Real.log (d + 1) + h) := by
  have e : ∀ i : ℕ, ((i : F[X]) + 1) = C ((i : F) + 1) := fun i => by simp
  refine ⟨⟨(natDegree_derivative_le X).trans (by have := hX.1.1; omega), fun i => ?_⟩, fun i j => ?_⟩
  · rw [coeff_derivative, e]
    exact (natDegree_mul_C_le _ _).trans (hX.1.2 (i + 1))
  · rw [coeff_derivative, e, coeff_mul_C]
    refine log_le_lem_533 (hX.2 (i + 1) j) h0 fun hi => ?_
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hX.1.1 hi), coeff_zero]

lemma log_of_poly_lem {X : F[X][X]} {d : ℕ} {h : ℝ} (hX : AuxNs5898 X d h)
    (h0 : 0 ≤ h) : AuxNs5898 (polySumDef_14 X) d (Real.log (d + 1) + h) := by
  refine ⟨⟨?_, fun i => ?_⟩, fun i j => ?_⟩
  · refine natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
    rw [coeff_eq_of_poly_lem_32,
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hX.1.1 (by exact_mod_cast hi)), derivative_zero]
  · rw [coeff_eq_of_poly_lem_32]
    exact (natDegree_derivative_le _).trans (by have := hX.1.2 i; omega)
  · rw [coeff_eq_of_poly_lem_32, coeff_derivative]
    refine log_le_lem_533 (hX.2 i (j + 1)) h0 fun hj => ?_
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hX.1.2 i) hj)

lemma log_of_poly_coeff_lem {B : F[X]} {d : ℕ} {h : ℝ} (hB : B.natDegree ≤ d)
    (hh : ∀ j, ht (B.coeff j) ≤ h) (h0 : 0 ≤ h) :
    AuxNs5898 (C (derivative B)) d (Real.log (d + 1) + h) := by
  refine of_poly_coeff_lem_33 ((natDegree_derivative_le B).trans (by omega)) (fun j => ?_)
    (by have := Real.log_nonneg (show (1 : ℝ) ≤ d + 1 by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
        linarith)
  rw [coeff_derivative]
  exact log_le_lem_533 (hh (j + 1)) h0 fun hj => coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB hj)

lemma of_poly_log_lem (hG : aux_sym_8606 G) {X : F[X][X]} {g : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hX : AuxNs5898 X g (Real.log (g + 1) + H)) : AuxNs5898 X (G^[1] g) (G^[1] g * (1 + H)) := by
  have h1 : g + 1 ≤ G^[1] g := by simpa using (aux_lem_6251 G hG).1 g
  have h1r : (g : ℝ) + 1 ≤ G^[1] g := by exact_mod_cast h1
  refine hX.mono (by omega) ?_
  have hl : Real.log (g + 1) ≤ g := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < g + 1 by positivity); linarith
  nlinarith [mul_nonneg (sub_nonneg.2 h1r) (by linarith : (0 : ℝ) ≤ 1 + H),
    mul_nonneg (Nat.cast_nonneg g : (0 : ℝ) ≤ g) hH]

lemma of_poly_lem_63 (hG : aux_sym_8606 G) {X : F[X][X]} {g k k' : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hk : k ≤ k') (hX : AuxNs5898 X (G^[k] g) (G^[k] g * (1 + H))) :
    AuxNs5898 X (G^[k'] g) (G^[k'] g * (1 + H)) := by
  have hm : G^[k] g ≤ G^[k'] g := (aux_lem_6251 G hG).2.2.2.1 k k' g g hk le_rfl
  refine hX.mono hm ?_
  have : (G^[k] g : ℝ) ≤ G^[k'] g := by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_right this (by linarith)

lemma of_poly_lem_226 (hG : aux_sym_8606 G) {X : F[X][X]} {g k j : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hkj : k < j) (hX : AuxNs5898 X (G^[j] g) (G^[j] g * (1 + G^[k] g * (1 + H)))) :
    AuxNs5898 X (G^[j + 1] g) (G^[j + 1] g * (1 + H)) := by
  have aux_sym_3452 := aux_lem_6251 G hG
  have hj : G^[j] g ≤ G^[j + 1] g := aux_sym_3452.2.2.2.1 j (j + 1) g g (by omega) le_rfl
  have hk : G^[k] g + 1 ≤ G^[j] g := by
    have h1 : G^[k] g < G (G^[k] g) := aux_sym_3452.1 _
    have h2 : G (G^[k] g) ≤ G^[j] g := by
      rw [← Function.iterate_succ_apply' G k g]
      exact aux_sym_3452.2.2.2.1 (k + 1) j g g hkj le_rfl
    omega
  have hsq : G^[j] g * G^[j] g ≤ G^[j + 1] g := (aux_sym_3452.2.2.2.2.1 j g _ _ le_rfl le_rfl).2.1
  refine hX.mono hj ?_
  have h_step_53081 : (G^[k] g : ℝ) + 1 ≤ G^[j] g := by exact_mod_cast hk
  have h_step_36302 : (G^[j] g : ℝ) * G^[j] g ≤ G^[j + 1] g := by exact_mod_cast hsq
  have h_step_14704 : (0 : ℝ) ≤ G^[k] g := Nat.cast_nonneg _
  have h_step_9096 : (0 : ℝ) ≤ G^[j] g := Nat.cast_nonneg _
  calc (G^[j] g : ℝ) * (1 + G^[k] g * (1 + H))
      ≤ G^[j] g * ((G^[k] g + 1) * (1 + H)) := by gcongr; nlinarith
    _ ≤ G^[j] g * (G^[j] g * (1 + H)) := by gcongr
    _ ≤ G^[j + 1] g * (1 + H) := by rw [← mul_assoc]; gcongr

lemma of_poly_lem_48 (hG : aux_sym_8606 G) {X Y : F[X][X]} {g k : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hX : AuxNs5898 X (G^[k] g) (G^[k] g * (1 + H))) (hY : AuxNs5898 Y (G^[k] g) (G^[k] g * (1 + H))) :
    AuxNs5898 (X * Y) (G^[k + 2] g) (G^[k + 2] g * (1 + H)) := by
  have h0 : (0 : ℝ) ≤ G^[k] g * (1 + H) := by positivity
  have := of_poly_lem_227 hG hX hY h0
  rw [← Function.iterate_succ_apply' G k g] at this
  exact of_poly_lem_226 hG hH (Nat.lt_succ_self k) this

lemma of_poly_lem_175 (hG : aux_sym_8606 G) {X Y : F[X][X]} {g k : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hX : AuxNs5898 X (G^[k] g) (G^[k] g * (1 + H))) (hY : AuxNs5898 Y (G^[k] g) (G^[k] g * (1 + H))) :
    AuxNs5898 (X + Y) (G^[k + 2] g) (G^[k + 2] g * (1 + H)) := by
  have h0 : (0 : ℝ) ≤ G^[k] g * (1 + H) := by positivity
  have := of_poly_lem_122 hG hX hY h0
  rw [← Function.iterate_succ_apply' G k g] at this
  exact of_poly_lem_226 hG hH (Nat.lt_succ_self k) this

lemma of_derivation_poly_lem_4 (hG : aux_sym_8606 G) {P : F[X][X]} {t y : K} {g : ℕ} {H : ℝ} (hM : AuxNs6188 P t y)
    (hP : auxDef_682 P g) (h_step_31056 : aux_decl_136 P ≤ H) {D : Derivation F K K} (hD : D t = 1) {a : K}
    (ha : aux_sym_96 F t y g H a) : aux_sym_96 F t y (G^[12] g) (G^[12] g * (1 + H)) (D a) := by
  obtain ⟨A, B, hB, aux_sym_1012, h_step_14542, h_step_17840, h_step_4549, he⟩ := ha
  have hH : 0 ≤ H := (coeff_le_of_poly_lem_8 P 0 0).1.trans h_step_31056
  have hPs : AuxNs5898 P g H := ⟨hP, fun i j => (coeff_le_of_poly_lem_8 P i j).2.trans h_step_31056⟩
  have hAs : AuxNs5898 A g H := ⟨aux_sym_1012, h_step_17840⟩
  have hBs : AuxNs5898 (C B) g H := of_poly_coeff_lem_33 h_step_14542 h_step_4549 hH
  have aux_sym_5417 : 0 ≤ Real.log ((g : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])
  have base : ∀ {X : F[X][X]}, AuxNs5898 X g H → AuxNs5898 X (G^[1] g) (G^[1] g * (1 + H)) :=
    fun hX => of_poly_log_lem hG hH (hX.mono le_rfl (by linarith))
  have aux_sym_5730 : ∀ {X : F[X][X]}, AuxNs5898 X g H →
      AuxNs5898 (derivative X) (G^[1] g) (G^[1] g * (1 + H)) :=
    fun hX => of_poly_log_lem hG hH (log_of_poly_lem_2 hX hH)
  have aux_sym_3391 : ∀ {X : F[X][X]}, AuxNs5898 X g H →
      AuxNs5898 (polySumDef_14 X) (G^[1] g) (G^[1] g * (1 + H)) :=
    fun hX => of_poly_log_lem hG hH (log_of_poly_lem hX hH)
  have hB' : AuxNs5898 (C (derivative B)) (G^[1] g) (G^[1] g * (1 + H)) :=
    of_poly_log_lem hG hH (log_of_poly_coeff_lem h_step_14542 h_step_4549 hH)
  have aux_sym_8729 : AuxNs5898 (derivative P * polySumDef_14 A) (G^[3] g) (G^[3] g * (1 + H)) :=
    of_poly_lem_48 hG hH (aux_sym_5730 hPs) (aux_sym_3391 hAs)
  have aux_sym_5471 : AuxNs5898 (derivative A * polySumDef_14 P) (G^[3] g) (G^[3] g * (1 + H)) :=
    of_poly_lem_48 hG hH (aux_sym_5730 hAs) (aux_sym_3391 hPs)
  have aux_sym_5185 : AuxNs5898 (derivative P * polySumDef_14 A + -(derivative A * polySumDef_14 P))
      (G^[5] g) (G^[5] g * (1 + H)) := of_poly_lem_175 hG hH aux_sym_8729 (of_poly_lem_99 aux_sym_5471)
  have aux_sym_9015 : AuxNs5898 (C B * (derivative P * polySumDef_14 A +
      -(derivative A * polySumDef_14 P))) (G^[7] g) (G^[7] g * (1 + H)) :=
    of_poly_lem_48 hG hH (of_poly_lem_63 hG hH (by norm_num) (base hBs)) aux_sym_5185
  have aux_sym_6276 : AuxNs5898 (derivative P * A) (G^[3] g) (G^[3] g * (1 + H)) :=
    of_poly_lem_48 hG hH (aux_sym_5730 hPs) (base hAs)
  have aux_sym_9640 : AuxNs5898 (C (derivative B) * (derivative P * A)) (G^[5] g) (G^[5] g * (1 + H)) :=
    of_poly_lem_48 hG hH (of_poly_lem_63 hG hH (by norm_num) hB') aux_sym_6276
  have hN : AuxNs5898 (C B * (derivative P * polySumDef_14 A +
      -(derivative A * polySumDef_14 P)) + -(C (derivative B) * (derivative P * A)))
      (G^[9] g) (G^[9] g * (1 + H)) :=
    of_poly_lem_175 hG hH aux_sym_9015 (of_poly_lem_99 (of_poly_lem_63 hG hH (by norm_num) aux_sym_9640))
  have M0 : AuxNs5898 (C B * C B) (G^[1] g) (G^[1] g * (1 + H)) := by
    simpa using of_poly_lem_227 hG hBs hBs hH
  have hMs : AuxNs5898 (C B * C B * derivative P) (G^[3] g) (G^[3] g * (1 + H)) :=
    of_poly_lem_48 hG hH M0 (aux_sym_5730 hPs)
  have h_step_9506 : AuxNs5898 P (G^[3] g) (G^[3] g * (1 + H)) :=
    of_poly_lem_63 hG hH (by norm_num) (base hPs)
  have aux_sym_8077 : ∀ X Y : F[X][X], auxDef_8561 t y (X * Y) = auxDef_8561 t y X * auxDef_8561 t y Y :=
    fun X Y => eval₂_mul _ _
  have eA : ∀ X Y : F[X][X], auxDef_8561 t y (X + Y) = auxDef_8561 t y X + auxDef_8561 t y Y :=
    fun X Y => eval₂_add _ _
  have aux_sym_2971 : ∀ X : F[X][X], auxDef_8561 t y (-X) = -auxDef_8561 t y X := fun X => by simp only [auxDef_8561, eval₂_neg]
  have aux_sym_2158 : ∀ Z : F[X], auxDef_8561 t y (C Z) = aeval t Z := fun Z => eval₂_C _ _
  have aux_sym_989 : aeval t B ≠ 0 := fun h => hM.transcendental ⟨B, hB, h⟩
  have aux_sym_4677 : auxDef_8561 t y (derivative P) ≠ 0 := ne_zero_of_poly_lem_20 hM
  have aux_sym_7333 : auxDef_8561 t y (C B * C B * derivative P) ≠ 0 := by
    rw [aux_sym_8077, aux_sym_8077, aux_sym_2158]; exact mul_ne_zero (mul_ne_zero aux_sym_989 aux_sym_989) aux_sym_4677
  obtain ⟨V, R, hR, hVs, hRs, h_step_44576⟩ := AuxNs209 hG hM h_step_9506 hMs (by positivity) aux_sym_7333
  rw [← Function.iterate_add_apply] at hVs hRs
  have h_step_33602 := of_poly_lem_226 hG hH (by norm_num : 3 < 3 + 3) hVs
  have h_step_46763 := of_poly_lem_226 hG hH (by norm_num : 3 < 3 + 3) hRs
  have h_step_8663 : AuxNs5898 V (G^[9] g) (G^[9] g * (1 + H)) := of_poly_lem_63 hG hH (by norm_num) h_step_33602
  have h_step_45425 := of_poly_lem_48 hG hH h_step_8663 hN
  have h_step_53157 := of_poly_lem_63 hG hH (by norm_num : 9 + 2 ≤ 12) h_step_45425
  have h_step_42106 : AuxNs5898 (C R) (G^[12] g) (G^[12] g * (1 + H)) :=
    of_poly_lem_63 hG hH (by norm_num) h_step_46763
  refine ⟨_, R, hR, h_step_53157.1, by simpa using h_step_42106.1.2 0, h_step_53157.2, fun j => by simpa using h_step_42106.2 0 j, ?_⟩
  change aeval t B * a = auxDef_8561 t y A at he
  have h2 := congrArg D he
  rw [Derivation.leibniz, Derivation.map_aeval, hD, of_derivation_poly_lem_6 hD] at h2
  have h3 := eq_of_derivation_poly_lem_10 (D := D) hM hD
  change aeval t R * D a = auxDef_8561 t y _
  rw [← h_step_44576]
  simp only [aux_sym_8077, eA, aux_sym_2971, aux_sym_2158, smul_eq_mul, mul_one] at h2 h3 ⊢
  linear_combination (auxDef_8561 t y V * aeval t B * auxDef_8561 t y (derivative P)) * h2
    - (auxDef_8561 t y V * aeval t (derivative B) * auxDef_8561 t y (derivative P)) * he
    + (auxDef_8561 t y V * aeval t B * auxDef_8561 t y (derivative A)) * h3

end AuxNs3019.AuxNs6255.AuxNs2153
