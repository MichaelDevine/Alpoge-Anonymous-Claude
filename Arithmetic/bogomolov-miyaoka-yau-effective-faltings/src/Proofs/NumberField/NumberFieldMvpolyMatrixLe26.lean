import Proofs.NumberField.NumberFieldPlaceMvpoly72
import Proofs.NumberField.NumberFieldFinrankRingHomLt
import Proofs.NumberField.NumberFieldFinrankLogLe7
import Proofs.NumberField.NumberFieldMvpolyIdealLe2

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat.AuxNs21
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 Module IsDedekindDomain
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

namespace AuxNs1009

theorem card_le_lem_325 (r : ℕ) : Fintype.card (aux_sym_371 r) ≤ Fintype.card (AuxNs4792 r) := by
  simp only [AuxNs4792, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

theorem aux_lem_13978 (r : ℕ) (hr : 1 ≤ r) : 8 * (r + 1) ^ 3 ≤ aux_decl_196 r * auxDef_11620 r + 1 := by
  simp only [aux_decl_196, auxDef_11620]
  have h : 1 ≤ 10 ^ 5 * r := by omega
  calc 8 * (r + 1) ^ 3 = 1 * (8 * (r + 1) ^ 3) := by ring
    _ ≤ 10 ^ 5 * r * (8 * (r + 1) ^ 3) := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.le_succ _

theorem card_le_lem_356 (r : ℕ) (hr : 1 ≤ r) : Fintype.card (AuxNs4792 r) ≤ auxDef_10076 r := by
  have hq := aux_lem_13978 r hr
  have aux_sym_10106 : (aux_decl_196 r * auxDef_11620 r + 1) ^ 2 ≤ auxDef_10076 r :=
    Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : (8 * (r + 1) ^ 3) ^ 2 ≤ (aux_decl_196 r * auxDef_11620 r + 1) ^ 2 := Nat.pow_le_pow_left hq 2
  have hc : Fintype.card (AuxNs4792 r) ≤ (8 * (r + 1) ^ 3) ^ 2 := by
    simp only [AuxNs4792, aux_sym_371, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring_nf
    nlinarith [Nat.zero_le (r ^ 6), Nat.zero_le (r ^ 4), Nat.zero_le (r ^ 3), Nat.zero_le r]
  omega

theorem aux_le_lem_5354 (r : ℕ) (hr : 1 ≤ r) : 3 ≤ auxDef_10076 r := by
  have hq := aux_lem_13978 r hr
  have h1 : (aux_decl_196 r * auxDef_11620 r + 1) ^ 1 ≤ auxDef_10076 r :=
    Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 1 ≤ (r + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  rw [pow_one] at h1
  omega

theorem le_of_number_field_lem_39 {F : Type} [Field F] [NumberField F] {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : AuxNs311 x θ a b) :
    aux_sym_4393 (a * b * (a + b)) ≤ 3 * θ := by
  have h1 := (AuxNs781.aux_sym_8249 F (a * b * (a + b)) 1).2
  have h2 := (AuxNs781.aux_sym_8249 F (a * b) (a + b)).1
  have h3 := (AuxNs781.aux_sym_8249 F a b).1
  obtain ⟨ha, hb', hab, -⟩ := hb.le
  linarith

theorem aux_le_lem_103 {F : Type} [Field F] [NumberField F] {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : AuxNs311 x θ a b) :
    0 ≤ θ :=
  le_trans (Real.log_nonneg (le_max_left _ _)) hb.le.1


theorem aux_eq_lem_5968 (t : ℕ) : ((aux_sym_5647 t : ℕ) : ℝ) = 30 * ((t : ℝ) + 1) := by
  simp [aux_sym_5647]

theorem aux_le_lem_836 (t : ℕ) (h N L l X c : ℝ) (hN : 0 ≤ N) (hL : 0 ≤ L) (hl : 1 ≤ l) (hX : l ^ 2 ≤ X) (hc : 0 ≤ c)
    (hlt : (2 + 1 / ((t : ℝ) + 1)) * N + (2 + 1 / ((t : ℝ) + 1)) * L + (c + 40 * ((aux_sym_5647 t : ℕ) : ℝ) ^ 2) * X < h) :
    h + 320 * (l ^ 2 + L) ≤ 500 * h ∧ 40 * ((aux_sym_5647 t : ℕ) : ℝ) ^ 2 ≤ h ∧
    N + (1 + 2 / ((aux_sym_5647 t : ℕ) : ℝ)) * L ≤ (1 / 2 - 4 / ((aux_sym_5647 t : ℕ) : ℝ)) * h ∧ c * X ≤ h := by
  rw [aux_eq_lem_5968] at hlt ⊢
  set s : ℝ := 1 / ((t : ℝ) + 1) with hs
  have aux_sym_799 : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one (by linarith)]; exact aux_sym_799
  have e2 : 2 / (30 * ((t : ℝ) + 1)) = s / 15 := by rw [hs]; field_simp; ring
  have aux_sym_755 : 4 / (30 * ((t : ℝ) + 1)) = 2 * s / 15 := by rw [hs]; field_simp; ring
  rw [e2, aux_sym_755]
  have hm : (36000 : ℝ) ≤ 40 * (30 * ((t : ℝ) + 1)) ^ 2 := by nlinarith
  have aux_sym_7560 : (1 : ℝ) ≤ l ^ 2 := by nlinarith
  have hX1 : (1 : ℝ) ≤ X := le_trans aux_sym_7560 hX
  have h_step_31711 : 0 ≤ c * X := mul_nonneg hc (by linarith)
  have h_step_16289 : 36000 * l ^ 2 ≤ 40 * (30 * ((t : ℝ) + 1)) ^ 2 * X := by nlinarith
  have hm1 : 40 * (30 * ((t : ℝ) + 1)) ^ 2 ≤ 40 * (30 * ((t : ℝ) + 1)) ^ 2 * X := by nlinarith
  have h_step_38299 : 0 ≤ (2 + s) * N := mul_nonneg (by linarith) hN
  have h_step_3799 : 0 ≤ (2 + s) * L := mul_nonneg (by linarith) hL
  have hsum : (c + 40 * (30 * ((t : ℝ) + 1)) ^ 2) * X = c * X + 40 * (30 * ((t : ℝ) + 1)) ^ 2 * X := by ring
  rw [hsum] at hlt
  refine ⟨by nlinarith, by linarith, ?_, by linarith⟩
  have hH : 0 ≤ h - (2 + s) * N - (2 + s) * L := by linarith
  have ha : 0 ≤ 1 / 2 - 2 * s / 15 := by linarith
  have aux_sym_5336 := mul_nonneg ha hH
  have aux_sym_5555 := mul_nonneg (mul_nonneg hs0.le (by linarith : (0 : ℝ) ≤ 7 - 4 * s)) hN
  have aux_sym_3657 := mul_nonneg (mul_nonneg hs0.le (by linarith : (0 : ℝ) ≤ 5 - 4 * s)) hL
  nlinarith

theorem mvpoly_eq_of_prime_lem (p : ℕ) [Fact p.Prime] {r : ℕ} (f : aux_sym_371 r) :
    symbol p 2 f.aux_decl_90 = ![symbol p 2 (X (.inl 0) : MvPolynomial (AuxNs4792 r) ℤ), symbol p 2 (X (.inl 1)),
      symbol p 2 (X (.inl 0) : MvPolynomial (AuxNs4792 r) ℤ) + symbol p 2 (X (.inl 1))] f.aux_sym_288 ∧
    symbol p 2 f.snd = ![symbol p 2 (X (.inl 1) : MvPolynomial (AuxNs4792 r) ℤ), symbol p 2 (X (.inl 0)),
      symbol p 2 (X (.inl 0))] f.aux_sym_288 := by
  simp only [aux_sym_371.aux_decl_90, aux_sym_371.snd]
  generalize f.aux_sym_288 = j
  fin_cases j <;> simp [symbol]

theorem mvpoly_of_prime_lem_2 (h_step_36098 : AuxNs1159) {p : ℕ} [Fact p.Prime] {ι : Type} (B A : MvPolynomial (Fin 2) (aux_sym_7932 p))
    (z : ι → AuxNs265 p) (i j : ι) :
    ev (aux_sym_7932 p) (fun _ : ι => 2) z (aux_sym_172 B A (symbol p 2 (X i : MvPolynomial ι ℤ)) (symbol p 2 (X j))) =
      aux_sym_172 B A (z i) (z j) := by
  have aux_sym_6589 := (h_step_36098 p 2 0 ι Empty (fun e => e.elim) z (by norm_num)).2.1
  have c0 : ∀ l, ev (aux_sym_7932 p) (fun _ : ι => 2) z ((symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 0) = (z l).coeff 0 :=
    fun l => by simpa using aux_sym_6589 (X l) 0 (by norm_num)
  have c1 : ∀ l, ev (aux_sym_7932 p) (fun _ : ι => 2) z ((symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 1) = (z l).coeff 1 :=
    fun l => by simpa using aux_sym_6589 (X l) 1 (by norm_num)
  have hae : ∀ (Q : MvPolynomial (Fin 2) (aux_sym_7932 p)) (x y : AuxNs1114 p 2 ι),
      ev (aux_sym_7932 p) (fun _ : ι => 2) z (aeval ![x, y] Q) =
        aeval ![ev (aux_sym_7932 p) (fun _ : ι => 2) z x, ev (aux_sym_7932 p) (fun _ : ι => 2) z y] Q := by
    intro Q x y
    have hf : (fun k => ev (aux_sym_7932 p) (fun _ : ι => 2) z (![x, y] k)) =
        ![ev (aux_sym_7932 p) (fun _ : ι => 2) z x, ev (aux_sym_7932 p) (fun _ : ι => 2) z y] := by
      funext k
      fin_cases k <;> rfl
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, hf]
  simp only [aux_sym_172, aux_sym_7010, map_add, map_mul, map_sub, map_pow, hae, c0, c1]

end AuxNs1009

open AuxNs1009 in
theorem aux_lem_19163 : AuxNs1009 := by
  intro h_step_36098 hbase hcov h_step_35614 E C hE hC t F _ _ x hx0 hx1
  by_contra hlt
  push_neg at hlt
  have hr : 10 ≤ aux_sym_5647 t := by simp only [aux_sym_5647]; omega
  have h_step_2971 : 3 ≤ auxDef_10076 (aux_sym_5647 t) := aux_le_lem_5354 _ (by omega)
  obtain ⟨a, b, hb⟩ := hbase F x hx0 hx1
  have hN := le_of_number_field_lem_37 x
  have hL := aux_le_lem_9731 F
  have hd : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    linarith [Real.log_nonneg h1]
  have hX : (1 + Real.log (finrank ℚ F)) ^ 2 ≤ (1 + Real.log (finrank ℚ F)) ^ E := pow_le_pow_right₀ hd hE
  have hcast : ((auxDef_2952 C t : ℕ) : ℝ) =
      (C (auxDef_10076 (aux_sym_5647 t)) (auxDef_10076 (aux_sym_5647 t)) : ℝ) + 40 * ((aux_sym_5647 t : ℕ) : ℝ) ^ 2 := by
    simp [auxDef_2952]
  rw [hcast] at hlt
  obtain ⟨h1, h2, h3, h4⟩ := aux_le_lem_836 t (aux_sym_4157.ht x) (aux_sym_4157.finrankIdealLogDef_6 x) (numberFieldFinrankLogDef_102 F) _ _ _ hN hL hd hX
    (Nat.cast_nonneg _) hlt
  have aux_sym_10493 : numberFieldFinrankLogDef_47 2 F = 320 * ((1 + Real.log (finrank ℚ F)) ^ 2 + numberFieldFinrankLogDef_102 F) := by
    simp only [numberFieldFinrankLogDef_47]; norm_num
  have h_step_21186 : 0 ≤ numberFieldFinrankLogDef_47 2 F := by rw [aux_sym_10493]; positivity
  obtain ⟨c, h_step_39646, hcz, hadm⟩ := hcov F x _ a b (aux_sym_5647 t) hr hb (by rw [aux_sym_10493]; linarith) h2 h3
  have h_step_54337 := aux_le_lem_103 hb
  obtain ⟨p, hp, σ, u, hu, h_step_32357, h_step_19372, aux_sym_398⟩ := hC _ h_step_2971 F (AuxNs4792 (aux_sym_5647 t)) (aux_sym_371 (aux_sym_5647 t)) (aux_sym_371 (aux_sym_5647 t))
    (Fin 6 → Fin (aux_decl_196 (aux_sym_5647 t) * auxDef_11620 (aux_sym_5647 t) + 1)) _ c (a * b * (a + b))
    (card_le_lem_356 _ (by omega)) (le_trans (card_le_lem_325 _) (card_le_lem_356 _ (by omega)))
    (le_trans (card_le_lem_325 _) (card_le_lem_356 _ (by omega)))
    (by simp [Fintype.card_fun, auxDef_10076]) le_rfl hb.eq.2
    (by
      rw [h_step_39646]
      have hK : (3 : ℝ) ≤ auxDef_10076 (aux_sym_5647 t) := by exact_mod_cast h_step_2971
      nlinarith [le_of_number_field_lem_39 hb])
    (by rw [h_step_39646]; linarith)
  have hp2 : p ≠ 2 := by omega
  obtain ⟨B, A, h_step_6520, hframe, hnz⟩ := h_step_35614 p hp2
  have hz : ∀ i : Fin 2, u ^ c.w (.inl i) * σ (c.z (.inl i)) = u * σ (![a, b] i) := fun i => by
    rw [(hcz i).1, (hcz i).2, pow_one]
  have hunit : IsUnit (u ^ c.w (.inl 0) * σ (c.z (.inl 0)) * (u ^ c.w (.inl 1) * σ (c.z (.inl 1))) *
      (u ^ c.w (.inl 0) * σ (c.z (.inl 0)) + u ^ c.w (.inl 1) * σ (c.z (.inl 1)))) := by
    rw [hz 0, hz 1]
    have e : u * σ (![a, b] 0) * (u * σ (![a, b] 1)) * (u * σ (![a, b] 0) + u * σ (![a, b] 1)) =
        u ^ 3 * σ (a * b * (a + b)) := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_mul, map_add]; ring
    rw [e]
    exact (hu.pow 3).mul h_step_32357
  obtain ⟨i, hi⟩ := hnz _ _ hunit
  have hP : ∀ f : aux_sym_371 (aux_sym_5647 t), aux_sym_172 (B i f.aux_sym_288) (A i f.aux_sym_288) (symbol p 2 f.aux_decl_90) (symbol p 2 f.snd) =
      aux_sym_172 (B i 0) (A i 0) (symbol p 2 (X (.inl 0) : MvPolynomial (AuxNs4792 (aux_sym_5647 t)) ℤ))
        (symbol p 2 (X (.inl 1))) := fun f => by
    obtain ⟨e1, e2⟩ := mvpoly_eq_of_prime_lem p f
    rw [e1, e2]
    exact hframe _ _ _ i f.aux_sym_288
  have aux_sym_6647 := aux_sym_398 _ (hadm p h_step_19372 (B i) (A i) _ (fun v => h_step_6520 i v) hP)
  rw [map_pow, mvpoly_of_prime_lem_2 h_step_36098] at aux_sym_6647
  exact hi (pow_eq_zero_iff (by simp [aux_decl_196]; omega) |>.mp aux_sym_6647)

end aux_sym_5167.Flat.AuxNs21
