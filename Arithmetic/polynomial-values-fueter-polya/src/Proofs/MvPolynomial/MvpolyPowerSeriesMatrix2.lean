module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly64
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyMem16

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs6255

open Finset

section h_step_11837

variable {R M : Type} [CommRing R] [Algebra ℚ R] {L : ℕ}

private def auxDef_8504 (S : AuxStruct2 R M L) (L' : ℕ) (h : L' ≤ L) : AuxStruct2 R M L' where
  V := S.V
  mono := S.mono
  zero_mem := S.zero_mem
  one_mem := S.one_mem
  neg_mem := S.neg_mem
  add_mem := S.add_mem
  mul_mem := S.mul_mem
  inv_mem j hj := S.inv_mem j (hj.trans h)

private theorem aux_mem_lem_849 (S : AuxStruct2 R M L) {a : R} {α α' : M → ℤ} {ρ ρ' : ℝ} {l l' : ℕ}
    (h : a ∈ S.V α ρ l) (hα : α = α') (hρ : ρ ≤ ρ') (hl : l ≤ l') : a ∈ S.V α' ρ' l' :=
  hα ▸ S.mono α ρ ρ' l l' hρ hl h

private theorem aux_mem_lem_1943 (S : AuxStruct2 R M L) {a : R} {l : ℕ} (h : a ∈ S.V 0 0 l) (m : ℕ) :
    a ^ m ∈ S.V 0 0 (m * l) := by
  induction m with
  | zero => simpa using S.one_mem
  | succ m ih =>
    rw [pow_succ]
    exact aux_mem_lem_849 S (S.mul_mem _ _ _ _ _ _ _ _ ih h) (by simp) (by simp)
      (le_of_eq (by ring))

private theorem alg_hom_mem_lem_44 (S : AuxStruct2 R M L) {m : ℕ} (hm : m ≤ L) :
    algebraMap ℚ R ((m.factorial : ℚ)⁻¹) ∈ S.V 0 0 m := by
  induction m with
  | zero => simpa using S.one_mem
  | succ m ih =>
    have e : ((m + 1).factorial : ℚ)⁻¹ = (m.factorial : ℚ)⁻¹ * ((m + 1 : ℕ) : ℚ)⁻¹ := by
      rw [Nat.factorial_succ]
      push_cast
      rw [mul_inv, mul_comm]
    rw [e, map_mul]
    exact aux_mem_lem_849 S
      (S.mul_mem _ _ _ _ _ _ _ _ (ih (by omega)) (S.inv_mem (m + 1) hm)) (by simp) (by simp) le_rfl

private theorem aux_le_lem_3976 (K l : ℕ) (hK : 1 ≤ K) :
    2 * K * l - K + 1 ≤ 2 * K * (l + 1) - K := by
  rw [mul_add]
  generalize 2 * K * l = P
  omega

private theorem aux_le_lem_7526 (K l l' : ℕ) (hl : 1 ≤ l) (hl' : 1 ≤ l') :
    2 * K * l - K + (2 * K * l' - K) + K ≤ 2 * K * (l + l') - K := by
  have h₁ : K ≤ 2 * K * l := by nlinarith
  have h₂ : K ≤ 2 * K * l' := by nlinarith
  rw [mul_add]
  omega

private def powerSeriesFinsetCoeffDef (hS : matrixDetFinsetDef_3) (S : AuxStruct2 R M L) (s N K : ℕ) (hK : 1 ≤ K)
    (hN : N ≤ 2 ^ K) :
    AuxStruct2 (PowerSeries R) M L where
  V α ρ l := {f | (∀ m < N, PowerSeries.coeff m f ∈ S.V α (ρ + m / s) (2 * K * l - K)) ∧
    (l = 0 → f = PowerSeries.C (PowerSeries.constantCoeff f))}
  mono α ρ ρ' l l' hρ hl f hf :=
    ⟨fun m hm => S.mono _ _ _ _ _ (by linarith)
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hl) _) (hf.1 m hm),
      fun h0 => hf.2 (by omega)⟩
  zero_mem α ρ l := ⟨fun m _ => by simpa using S.zero_mem _ _ _, fun _ => by simp⟩
  one_mem := by
    refine ⟨fun m _ => ?_, fun _ => by simp⟩
    rw [PowerSeries.coeff_one]
    split_ifs with h
    · subst h
      simpa using S.one_mem
    · exact S.zero_mem _ _ _
  neg_mem α ρ l f hf := by
    refine ⟨fun m hm => by simpa using S.neg_mem _ _ _ _ (hf.1 m hm), fun h0 => ?_⟩
    simp only [map_neg]
    rw [← hf.2 h0]
  add_mem α ρ l a b ha hb := by
    refine ⟨fun m hm => ?_, fun h => absurd h (Nat.succ_ne_zero _)⟩
    rw [map_add]
    exact S.mono _ _ _ _ _ le_rfl (aux_le_lem_3976 K l hK)
      (S.add_mem _ _ _ _ _ (ha.1 m hm) (hb.1 m hm))
  mul_mem α β ρ ρ' l l' a b ha hb := by
    refine ⟨fun m hm => ?_, fun h => ?_⟩
    · rcases Nat.eq_zero_or_pos l with rfl | hl
      · rw [ha.2 rfl, PowerSeries.coeff_C_mul]
        have h₀ := ha.1 0 (by omega)
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h₀
        exact aux_mem_lem_849 S (S.mul_mem _ _ _ _ _ _ _ _ h₀ (hb.1 m hm)) rfl
          (le_of_eq (by simp; ring)) (le_of_eq (by simp))
      rcases Nat.eq_zero_or_pos l' with rfl | hl'
      · rw [hb.2 rfl, PowerSeries.coeff_mul_C]
        have h₀ := hb.1 0 (by omega)
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h₀
        exact aux_mem_lem_849 S (S.mul_mem _ _ _ _ _ _ _ _ (ha.1 m hm) h₀) rfl
          (le_of_eq (by simp; ring)) (le_of_eq (by simp))
      rw [PowerSeries.coeff_mul]
      have hsum := (hS R M L S).1 (ℕ × ℕ) (antidiagonal m)
        (fun q => PowerSeries.coeff q.1 a * PowerSeries.coeff q.2 b)
        (α + β) (ρ + ρ' + m / s) (2 * K * l - K + (2 * K * l' - K)) K
        (by rw [Finset.Nat.card_antidiagonal]; omega) (fun q hq => ?_)
      · exact S.mono _ _ _ _ _ le_rfl (aux_le_lem_7526 K l l' hl hl') hsum
      · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
        have hm' : (m : ℝ) = q.1 + q.2 := by exact_mod_cast hq.symm
        exact aux_mem_lem_849 S
          (S.mul_mem _ _ _ _ _ _ _ _ (ha.1 q.1 (by omega)) (hb.1 q.2 (by omega))) rfl
          (le_of_eq (by rw [hm', add_div]; ring)) le_rfl
    · have h₁ : l = 0 := by omega
      have h₂ : l' = 0 := by omega
      rw [ha.2 h₁, hb.2 h₂]
      simp
  inv_mem j hj := by
    refine ⟨fun m _ => ?_, fun h => absurd h one_ne_zero⟩
    rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
    split_ifs with h
    · subst h
      simpa using S.mono _ _ _ _ _ le_rfl (by omega) (S.inv_mem j hj)
    · exact S.zero_mem _ _ _

end h_step_11837

section Series

variable {R M : Type} [CommRing R] [Algebra ℚ R] {L : ℕ} (hS : matrixDetFinsetDef_3) (S : AuxStruct2 R M L)
  {s N K : ℕ} (hK : 1 ≤ K) (hN : N ≤ 2 ^ K)

private theorem aux_le_lem_3012 (K l : ℕ) (hK : 1 ≤ K) : l ≤ 2 * K * l - K := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  have h₁ : l ≤ K * l := Nat.le_mul_of_pos_left l hK
  have h₂ : K ≤ K * l := Nat.le_mul_of_pos_right K hl
  have h₃ : 2 * K * l = K * l + K * l := by ring
  omega

include hS in
private theorem mem_of_power_series_coeff_lem {f : PowerSeries R} {α : M → ℤ} {ρ : ℝ} {l : ℕ}
    (h : ∀ m < N, PowerSeries.coeff m f ∈ S.V α (ρ + m / s) l) :
    f ∈ (powerSeriesFinsetCoeffDef hS S s N K hK hN).V α ρ (l + 1) :=
  ⟨fun m hm => S.mono _ _ _ _ _ le_rfl ((aux_le_lem_3012 K l hK).trans
    (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.le_succ l)) _)) (h m hm),
    fun h0 => absurd h0 (Nat.succ_ne_zero _)⟩

include hS in
private theorem power_series_mem_lem_2 {a : R} {α : M → ℤ} {ρ : ℝ} {l : ℕ} (h : a ∈ S.V α ρ l) :
    PowerSeries.C a ∈ (powerSeriesFinsetCoeffDef hS S s N K hK hN).V α ρ l := by
  refine ⟨fun m _ => ?_, fun _ => by simp⟩
  rw [PowerSeries.coeff_C]
  split_ifs with hm
  · subst hm
    simpa using S.mono _ _ _ _ _ le_rfl (aux_le_lem_3012 K l hK) h
  · exact S.zero_mem _ _ _

include hS in
private theorem power_series_coeff_mem_lem {f : PowerSeries R} {α : M → ℤ} {ρ : ℝ} {l : ℕ}
    (h : f ∈ (powerSeriesFinsetCoeffDef hS S s N K hK hN).V α ρ l) {m : ℕ} (hm : m < N) :
    PowerSeries.coeff m f ∈ S.V α (ρ + m / s) (2 * K * l) :=
  S.mono _ _ _ _ _ le_rfl (Nat.sub_le _ _) (h.1 m hm)

include hS in
private theorem aux_mem_lem_986 {a : R} {l : ℕ} (h : a ∈ S.V 0 0 l) (h_step_10567 : N ≤ L) :
    powerSeriesDef_32 a ∈ (powerSeriesFinsetCoeffDef hS S s N K hK hN).V 0 0 (N * (l + 1) + 1) := by
  refine mem_of_power_series_coeff_lem hS S hK hN fun m hm => ?_
  rw [powerSeriesDef_32, PowerSeries.coeff_mk, Algebra.smul_def]
  have hc : m + m * l ≤ N * (l + 1) := by nlinarith
  exact aux_mem_lem_849 S (S.mul_mem _ _ _ _ _ _ _ _ (alg_hom_mem_lem_44 S (by omega))
    (aux_mem_lem_1943 S h m)) (by simp) (by simp only [add_zero, zero_add]; positivity) hc

end Series

private theorem matrix_det_mem_lem (hS : matrixDetFinsetDef_3) {B M ι : Type} [CommRing B] [Algebra ℚ B] [Fintype M]
    [Fintype ι] [DecidableEq ι] {L : ℕ} (T : AuxStruct2 B M L) (θ : B) (δ : M → ℕ → B)
    (W : M → ℕ → Matrix ι ι B) (n : ℕ) (r : ℝ) (l₁ l₂ : ℕ) (w : M → ℕ → M → ℤ)
    (hθ : θ ∈ T.V 0 r l₁) (hδ : ∀ l, ∀ j < n, δ l j ∈ T.V (-w l j) r l₁)
    (hW : ∀ l, ∀ j < n, ∀ a b, W l j a b ∈ T.V (w l j) 6 l₂) :
    (θ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, δ l j • W l j).det ∈
      T.V 0 (Fintype.card ι * (r + 6))
        (Fintype.card ι * (l₁ + l₂ + n + Fintype.card M + 1 + Fintype.card ι)) := by
  have h_step_1308 : ∀ a b, (θ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, δ l j • W l j) a b ∈
      T.V 0 (r + 6) (l₁ + l₂ + n + Fintype.card M + 1) := by
    intro a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have h₁ : θ * (1 : Matrix ι ι B) a b ∈ T.V 0 (r + 6) (l₁ + l₂ + n + Fintype.card M) := by
      have h1 : (1 : Matrix ι ι B) a b ∈ T.V 0 0 0 := by
        rw [Matrix.one_apply]
        split_ifs
        · exact T.one_mem
        · exact T.zero_mem _ _ _
      exact aux_mem_lem_849 T (T.mul_mem _ _ _ _ _ _ _ _ hθ h1) (by simp) (by linarith) (by omega)
    have h₂ : ∑ l, ∑ j ∈ range n, δ l j * W l j a b ∈
        T.V 0 (r + 6) (l₁ + l₂ + n + Fintype.card M) := by
      refine (hS B M L T).1 M univ _ 0 (r + 6) (l₁ + l₂ + n) (Fintype.card M)
        (by rw [Finset.card_univ]; exact (Nat.lt_two_pow_self (n := _)).le) fun l _ => ?_
      refine (hS B M L T).1 ℕ (range n) _ 0 (r + 6) (l₁ + l₂) n
        (by rw [Finset.card_range]; exact (Nat.lt_two_pow_self (n := _)).le) fun j hj => ?_
      have hj' := mem_range.1 hj
      exact aux_mem_lem_849 T (T.mul_mem _ _ _ _ _ _ _ _ (hδ l j hj') (hW l j hj' a b))
        (by simp) (by linarith) le_rfl
    exact T.add_mem _ _ _ _ _ h₁ h₂
  have h := (hS B M L T).2.2 ι _ 0 0 (fun _ => r + 6) 0 _ (fun a b => by simpa using h_step_1308 a b)
  exact aux_mem_lem_849 T h (by simp) (le_of_eq (by simp; ring)) le_rfl

private theorem sum_eq_lem_252 {M : Type} [DecidableEq M] (β : M →₀ ℕ) :
    ((0 : M → ℤ) + β.sum fun j k => k • (Pi.single j (1 : ℤ) : M → ℤ)) = fun i => (β i : ℤ) := by
  ext i
  simp only [Pi.add_apply, Pi.zero_apply, zero_add, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
    Pi.single_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj])
    (fun hi => by simp_all [Finsupp.mem_support_iff])]
  simp

section Bounds

open aux_sym_5167.V.aux_sym_7037

private theorem aux_le_lem_8223 (x n : ℕ) (h : n ≤ x + 2) : (x + 2) ^ n ≤ (x + 2) ^ (x + 2) :=
  Nat.pow_le_pow_right (by omega) h

private theorem aux_le_lem_6138 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (a m k D : ℕ) (hD : G (G (a + m + k)) ≤ D) :
    4 * (k + 1) * (2 + (m + 1) * (36 * a * (8 * (k + 1)) + 6)) ≤ D := by
  set u := a + m + k with hu
  set x := G u with hxu
  have hx : (u + 2) ^ 2 ≤ x := (aux_le_lem_8223 u 2 (by omega)).trans (hG.2 u)
  have h_step_28230 : 4 ≤ x := le_trans (by nlinarith) hx
  have h_step_14152 : (x + 2) ^ 6 ≤ D := ((aux_le_lem_8223 x 6 (by omega)).trans (hG.2 x)).trans hD
  have h1 : 4 * (k + 1) * (2 + (m + 1) * (36 * a * (8 * (k + 1)) + 6)) ≤
      4 * (u + 1) * (2 + (u + 1) * (36 * u * (8 * (u + 1)) + 6)) := by
    have : a ≤ u := by omega
    have : m ≤ u := by omega
    have : k ≤ u := by omega
    gcongr
  have h2 : 4 * (u + 1) * (2 + (u + 1) * (36 * u * (8 * (u + 1)) + 6)) ≤
      1296 * ((u + 2) ^ 2) ^ 2 := by
    ring_nf
    nlinarith [Nat.zero_le (u ^ 4), Nat.zero_le (u ^ 3), Nat.zero_le (u ^ 2), Nat.zero_le u]
  have h3 : 1296 * ((u + 2) ^ 2) ^ 2 ≤ 1296 * x ^ 2 := by gcongr
  have h4 : 1296 * x ^ 2 ≤ (x + 2) ^ 6 :=
    calc 1296 * x ^ 2 = 6 ^ 4 * x ^ 2 := by norm_num
      _ ≤ (x + 2) ^ 4 * (x + 2) ^ 2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 4) (Nat.pow_le_pow_left (by omega) 2)
      _ = (x + 2) ^ 6 := by ring
  exact h1.trans (h2.trans (h3.trans (h4.trans h_step_14152)))

private theorem aux_le_lem_1326 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (u D : ℕ) (hD : G (G u) ≤ D) : 216 ≤ D := by
  have hx : (u + 2) ^ 2 ≤ G u := (aux_le_lem_8223 u 2 (by omega)).trans (hG.2 u)
  have h_step_28230 : 4 ≤ G u := le_trans (by simpa using Nat.pow_le_pow_left (show 2 ≤ u + 2 by omega) 2) hx
  have h3 : (G u + 2) ^ 3 ≤ D := ((aux_le_lem_8223 (G u) 3 (by omega)).trans (hG.2 (G u))).trans hD
  have aux_sym_10106 : 6 ^ 3 ≤ (G u + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  norm_num at aux_sym_10106
  omega

private theorem aux_le_lem_1902 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) (hb : 216 ≤ b) :
    1000 ≤ G (G b) ∧ 64 * b + 64 ≤ G (G b) ∧ G (64 * b) ≤ G (G b) ∧
      G (G b) ^ 5 ≤ G (G (G b)) := by
  set z := G b with hz
  have hz2 : (b + 2) ^ 2 ≤ z := (aux_le_lem_8223 b 2 (by omega)).trans (hG.2 b)
  have hbz : 64 * b + 128 ≤ z := le_trans (by nlinarith) hz2
  have hy : z + 2 ≤ G z := by simpa using (aux_le_lem_8223 z 1 (by omega)).trans (hG.2 z)
  refine ⟨by omega, by omega, hG.1 (by omega), ?_⟩
  set y := G z
  calc y ^ 5 ≤ (y + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    _ ≤ (y + 2) ^ (y + 2) := aux_le_lem_8223 y 5 (by omega)
    _ ≤ G y := hG.2 y

private theorem aux_le_lem_10034 (m a k D s : ℕ) (hs : s = 8 * (k + 1))
    (h : 4 * (k + 1) * (2 + (m + 1) * (36 * a * (8 * (k + 1)) + 6)) ≤ D) :
    2 * (D : ℝ) * (2 + ((m : ℝ) + 1) * (36 * (a : ℝ) * s + 6) + 2 * D / s) ≤
      (D : ℝ) ^ 2 / (k + 1) := by
  subst hs
  have hc : (4 * (k + 1) * (2 + (m + 1) * (36 * a * (8 * (k + 1)) + 6)) : ℝ) ≤ D := by
    exact_mod_cast h
  have hk : (0 : ℝ) < k + 1 := by positivity
  have e1 : 2 * (D : ℝ) * (2 * D / (8 * (k + 1))) * (k + 1) = D ^ 2 / 2 := by
    field_simp
    ring
  push_cast
  rw [le_div_iff₀ hk]
  nlinarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]

private theorem aux_le_lem_7005 (c M m D y : ℕ) (h : 64 * (c + M + m + D) + 64 ≤ y) :
    (m + 1) * (y + 1 + y + 2 * D + M + 1 + (m + 1)) ≤ 6 * y ^ 2 ∧ 2 * D * (0 + M + 1) + 1 ≤ y ^ 2 ∧
      2 * (2 * D) * (c + 6 * y ^ 2 + y ^ 2) ≤ 16 * y ^ 3 ∧
      2 * (2 * D) * (y ^ 2 + 6 * y ^ 2) ≤ 16 * y ^ 3 ∧ 2 * D * (16 * y ^ 3 + 2 * D) ≤ y ^ 5 := by
  have h1 : m + 1 ≤ y := by omega
  have h2 : y + 1 + y + 2 * D + M + 1 + (m + 1) ≤ 6 * y := by omega
  have h3 : 2 * D ≤ y := by omega
  have h4 : M + 1 ≤ y := by omega
  have h5 : c ≤ y ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) y)
  have aux_sym_10106 : 2 * (2 * D) ≤ 2 * y := by omega
  have h7 : 17 ≤ y := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc (m + 1) * (y + 1 + y + 2 * D + M + 1 + (m + 1)) ≤ y * (6 * y) := Nat.mul_le_mul h1 h2
      _ = 6 * y ^ 2 := by ring
  · have : 2 * D * (0 + M + 1) ≤ (y / 2) * y := by
      rw [zero_add]
      exact Nat.mul_le_mul (by omega) h4
    have : (y / 2) * y + 1 ≤ y * y := by
      have : y / 2 + 1 ≤ y := by omega
      nlinarith
    nlinarith
  · calc 2 * (2 * D) * (c + 6 * y ^ 2 + y ^ 2) ≤ (2 * y) * (8 * y ^ 2) :=
          Nat.mul_le_mul aux_sym_10106 (by omega)
      _ = 16 * y ^ 3 := by ring
  · calc 2 * (2 * D) * (y ^ 2 + 6 * y ^ 2) ≤ (2 * y) * (8 * y ^ 2) := Nat.mul_le_mul aux_sym_10106 (by omega)
      _ = 16 * y ^ 3 := by ring
  · calc 2 * D * (16 * y ^ 3 + 2 * D) ≤ y * (16 * y ^ 3 + y) := Nat.mul_le_mul h3 (by omega)
      _ = 16 * y ^ 4 + y ^ 2 := by ring
      _ ≤ 17 * y ^ 4 := by nlinarith [Nat.pow_le_pow_right (by omega : 0 < y) (by norm_num : 2 ≤ 4)]
      _ ≤ y * y ^ 4 := Nat.mul_le_mul_right _ h7
      _ = y ^ 5 := by ring

end Bounds

open AuxNs6447 in
theorem aux_lem_8879 : cardCoeffDef := by
  classical
  intro G hG h_step_39576 h_step_35283 h_step_4434 h_step_26759 h_step_40647 h_step_51424 h_step_9196 k K _ _ _ _ 𝓑 M _ _ P Y 𝒪 e Φ Φ₀ c k' D L
    S hD hL hA hW hinv hφ hφ' β
  have hD' : G (G (Fintype.card M + 𝓑.m + k')) ≤ D := hD
  have h_step_7159 := aux_le_lem_6138 hG (Fintype.card M) 𝓑.m k' D hD'
  have h_step_37931 := aux_le_lem_1326 hG _ D hD'
  obtain ⟨hy1, hyb, hyg, h_step_12382⟩ := aux_le_lem_1902 hG (c + Fintype.card M + 𝓑.m + D) (by omega)
  have aux_sym_7114 : G^[3] (c + Fintype.card M + 𝓑.m + D) = G (G (G (c + Fintype.card M + 𝓑.m + D))) := rfl
  rw [aux_sym_7114]
  obtain ⟨y, hy⟩ : ∃ y, y = G (G (c + Fintype.card M + 𝓑.m + D)) := ⟨_, rfl⟩
  rw [← hy] at hy1 hyb hyg h_step_12382 ⊢
  have hgy : G (c + Fintype.card M + 64 * D) ≤ y :=
    (hG.1 (by omega : c + Fintype.card M + 64 * D ≤ 64 * (c + Fintype.card M + 𝓑.m + D))).trans hyg
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = 8 * (k' + 1) := ⟨_, rfl⟩
  set p : M ↪ M := Function.Embedding.refl M with hp
  obtain ⟨κ, γ, χ, h_step_9502, hB⟩ := h_step_40647 k K 𝓑 M M P Y 𝒪 p
  obtain ⟨⟨aux_sym_7788, hT, -⟩, -⟩ := h_step_9196 k K 𝓑 M P
  have hmul : ∀ x₁ x₂ : P.L,
      mvpolyPowerSeriesDef P p (x₁ * x₂) = mvpolyPowerSeriesDef P p x₁ * mvpolyPowerSeriesDef P p x₂ := by
    have h_step_8167 : ∀ x, mvpolyPowerSeriesDef P p x = PowerSeries.map (MvPolynomial.aeval fun a =>
        ∑ j, MvPolynomial.C (aux_sym_317 P (.inr (p j)) a) * MvPolynomial.X j).toRingHom (aux_sym_7788 x) := by
      intro x
      ext m
      simp [mvpolyPowerSeriesDef, aux_sym_6637, PowerSeries.coeff_map, hT]
    intro x₁ x₂
    rw [h_step_8167, h_step_8167, h_step_8167, map_mul, map_mul]
  have ht : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  have hN₀ : aux_decl_270 P 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => by
    rw [Nat.cast_zero, zero_sub, neg_ne_zero, map_ne_zero]
    exact ht
  have hκ : IsUnit κ := PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hB.const]; exact isUnit_one)
  have h_step_41139 : ∀ l j, PowerSeries.constantCoeff (γ l j) = 0 := fun l j => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact PowerSeries.X_pow_dvd_iff.1 (h_step_9502.1 l j) 0 (by omega)
  obtain ⟨S', hC, hX, -, h_step_36023⟩ := h_step_26759 P.L M L S 0 M fun i => Pi.single i 1
  obtain ⟨θ, δ, hθ₀, hθ, hδ⟩ := h_step_39576 (MvPolynomial M P.L) M (c + Fintype.card M + 64 * D) (2 * D)
    (auxDef_8504 S' (2 * (2 * D)) (by omega)) MvPolynomial.X
    (fun l n i j => MvPolynomial.C (𝒪.coeff (.inr i) j (Y.auxDef_2833 l n i))) κ γ χ s (by omega)
    (by omega) hB (fun i => by rw [Pi.single_neg]; exact hX i)
    (fun l n i j hn hj =>
      aux_mem_lem_849 S' (hC _ _ _ _ (hA l n i j (by omega))) rfl le_rfl (by omega))
  have hδ₀ : ∀ l, ∀ j < 2 * D, PowerSeries.constantCoeff (δ l j) = 0 := by
    intro l j hj
    obtain ⟨q, hq⟩ := (hδ l j hj).2
    have h := congrArg PowerSeries.constantCoeff hq
    rw [map_sub, map_mul, map_mul, hθ₀, h_step_41139, hB.const, map_mul, map_pow,
      PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul] at h
    linear_combination -h
  have hK1 : 1 ≤ 2 * D := by omega
  have hN2 : 2 * D ≤ 2 ^ (2 * D) := (Nat.lt_two_pow_self (n := _)).le
  set T := powerSeriesFinsetCoeffDef h_step_4434 S' s (2 * D) (2 * D) hK1 hN2 with h_step_53689
  have h_step_24697 : θ ∈ T.V 0 (36 * Fintype.card M * s) (y + 1) :=
    mem_of_power_series_coeff_lem h_step_4434 S' hK1 hN2 fun m hm => S'.mono _ _ _ _ _ le_rfl hgy (hθ m hm)
  have h_step_50908 : ∀ l, ∀ j < 2 * D,
      δ l j ∈ T.V (-(Pi.single l ((j : ℤ) + 1))) (36 * Fintype.card M * s) (y + 1) :=
    fun l j hj => mem_of_power_series_coeff_lem h_step_4434 S' hK1 hN2 fun m hm =>
      aux_mem_lem_849 S' ((hδ l j hj).1 m hm) (Pi.single_neg _ _) le_rfl hgy
  have h_step_54597 : ∀ l, ∀ j < 2 * D, ∀ a b,
      ((Φ.aux_decl_420 (Y.aux_sym_308 l j)).map fun x => PowerSeries.C (MvPolynomial.C x)) a b ∈
        T.V (Pi.single l ((j : ℤ) + 1)) 6 y ∧
      ((Φ₀.aux_decl_420 (Y.aux_sym_308 l j)).map fun x => PowerSeries.C (MvPolynomial.C x)) a b ∈
        T.V (Pi.single l ((j : ℤ) + 1)) 6 y := by
    intro l j hj a b
    rw [Matrix.map_apply, Matrix.map_apply]
    exact ⟨power_series_mem_lem_2 h_step_4434 S' hK1 hN2
        (hC _ _ _ _ (S.mono _ _ _ _ _ le_rfl (by omega) (hW l j a b (by omega)).1)),
      power_series_mem_lem_2 h_step_4434 S' hK1 hN2
        (hC _ _ _ _ (S.mono _ _ _ _ _ le_rfl (by omega) (hW l j a b (by omega)).2))⟩
  obtain ⟨hc₁, hc₂, hc₃, hc₄, h_step_26086⟩ := aux_le_lem_7005 c (Fintype.card M) 𝓑.m D y (by omega)
  have hcd : Fintype.card (Fin (𝓑.m + 1)) *
      (y + 1 + y + 2 * D + Fintype.card M + 1 + Fintype.card (Fin (𝓑.m + 1))) ≤ 6 * y ^ 2 := by
    simpa only [Fintype.card_fin] using hc₁
  have h_step_9963 := aux_mem_lem_849 T (matrix_det_mem_lem h_step_4434 T θ δ
    (fun l j => (Φ.aux_decl_420 (Y.aux_sym_308 l j)).map fun x => PowerSeries.C (MvPolynomial.C x)) (2 * D)
    (36 * Fintype.card M * s) (y + 1) y (fun l j => Pi.single l ((j : ℤ) + 1)) h_step_24697 h_step_50908
    fun l j hj a b => (h_step_54597 l j hj a b).1) rfl
    (le_of_eq (by simp) : ((Fintype.card (Fin (𝓑.m + 1)) : ℕ) : ℝ) * (36 * Fintype.card M * s + 6) ≤
      ((𝓑.m : ℝ) + 1) * (36 * Fintype.card M * s + 6)) hcd
  have aux_sym_6653 := aux_mem_lem_849 T (matrix_det_mem_lem h_step_4434 T θ δ
    (fun l j => (Φ₀.aux_decl_420 (Y.aux_sym_308 l j)).map fun x => PowerSeries.C (MvPolynomial.C x)) (2 * D)
    (36 * Fintype.card M * s) (y + 1) y (fun l j => Pi.single l ((j : ℤ) + 1)) h_step_24697 h_step_50908
    fun l j hj a b => (h_step_54597 l j hj a b).2) rfl
    (le_of_eq (by simp) : ((Fintype.card (Fin (𝓑.m + 1)) : ℕ) : ℝ) * (36 * Fintype.card M * s + 6) ≤
      ((𝓑.m : ℝ) + 1) * (36 * Fintype.card M * s + 6)) hcd
  have aux_sym_4200 : ∀ e' : ℕ, (∀ i, ((e' : P.L) - P.x (.inr i) 𝓑.t)⁻¹ ∈ S.V (Pi.single i 1) 0 0) →
      powerSeriesDef_32 (∑ i, MvPolynomial.C ((e' : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹ * MvPolynomial.X i) ∈
        T.V 0 0 (y ^ 2) := by
    intro e' aux_sym_7719
    have ha : (∑ i, MvPolynomial.C ((e' : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹ * MvPolynomial.X i) ∈
        S'.V 0 0 (0 + Fintype.card M) := by
      refine (h_step_4434 _ _ _ S').1 M univ _ 0 0 0 (Fintype.card M)
        (by rw [Finset.card_univ]; exact (Nat.lt_two_pow_self (n := _)).le) fun i _ => ?_
      exact aux_mem_lem_849 S' (S'.mul_mem _ _ _ _ _ _ _ _ (hC _ _ _ _ (aux_sym_7719 i)) (hX i)) (by simp)
        (by simp) (by simp)
    exact T.mono _ _ _ _ _ le_rfl hc₂ (aux_mem_lem_986 h_step_4434 S' hK1 hN2 ha (by omega))
  have h_step_2298 := aux_sym_4200 e fun i => by
    rw [← neg_sub, inv_neg]
    exact S.neg_mem _ _ _ _ (hinv i).1
  have h_step_30863 := aux_sym_4200 0 fun i => by
    rw [Nat.cast_zero, zero_sub, inv_neg]
    exact S.neg_mem _ _ _ _ (hinv i).2
  have h_step_39044 : PowerSeries.C (MvPolynomial.C (aux_decl_270 P e / aux_decl_270 P 0)) ∈ T.V 0 2 c :=
    power_series_mem_lem_2 h_step_4434 S' hK1 hN2 (hC _ _ _ _ hφ)
  have h_step_44540 := T.mul_mem _ _ _ _ _ _ _ _ (T.mul_mem _ _ _ _ _ _ _ _ h_step_39044 h_step_9963) h_step_30863
  have h_step_49029 := T.mul_mem _ _ _ _ _ _ _ _ h_step_2298 aux_sym_6653
  have h_step_3933 : IsUnit (PowerSeries.C (MvPolynomial.C (aux_decl_270 P 0)) :
      PowerSeries (MvPolynomial M P.L)) := ((isUnit_iff_ne_zero.2 hN₀).map _).map _
  have key := aux_lem_26487 _ (hκ.pow _) h_step_3933 (h_step_51424 k K 𝓑 M M P Y e Φ p κ γ h_step_9502 (2 * D))
    (h_step_51424 k K 𝓑 M M P Y 0 Φ₀ p κ γ h_step_9502 (2 * D))
    (matrix_det_mem_lem_3 _ θ κ γ δ _ (2 * D) fun l j hj => (hδ l j hj).2)
    (matrix_det_mem_lem_3 _ θ κ γ δ _ (2 * D) fun l j hj => (hδ l j hj).2)
    (by rw [← hmul, div_mul_cancel₀ _ hN₀])
    (by rw [← map_mul, ← map_mul, div_mul_cancel₀ _ hN₀])
  set cd : ℝ := ((𝓑.m : ℝ) + 1) * (36 * Fintype.card M * s + 6) with h_step_47321
  have hρ : ∀ m < 2 * D, (m : ℝ) / s ≤ 2 * D / s := fun m hm => by
    have : (m : ℝ) ≤ 2 * D := by exact_mod_cast hm.le
    gcongr
  have H := h_step_35283 (MvPolynomial M P.L) M L S' D (16 * y ^ 3) (2 + cd + 2 * D / s) _ _ _
    (by rw [map_mul, power_series_eq_lem_20, det_eq_lem_57 _ _ _ _ hθ₀ hδ₀, one_mul]) key
    (fun m hm => ⟨aux_mem_lem_849 S' (power_series_coeff_mem_lem h_step_4434 S' hK1 hN2 h_step_44540 hm) (by simp)
      (by have := hρ m hm; simp only [add_zero]; linarith) hc₃,
      aux_mem_lem_849 S' (power_series_coeff_mem_lem h_step_4434 S' hK1 hN2 h_step_49029 hm) (by simp)
      (by have := hρ m hm; simp only [zero_add]; linarith) hc₄⟩)
  have hH : aux_sym_6637 (fun i => aux_sym_317 P (.inr i)) (mvpolyDef_171 P e D) =
      matrixDetDef_10 (fun m => PowerSeries.coeff m (mvpolyPowerSeriesDef P p (aux_decl_270 P e / aux_decl_270 P 0))) D := by
    rw [mvpolyDef_171, matrixDetDef_10, matrixDetDef_10, aux_sym_6637, AlgHom.map_det]
    congr 1
    ext i j
    simp [mvpolyPowerSeriesDef, aux_sym_6637, hp]
  rw [hH]
  refine aux_mem_lem_849 S (h_step_36023 _ _ _ _ H β) (sum_eq_lem_252 β) ?_ ?_
  · exact aux_le_lem_10034 𝓑.m (Fintype.card M) k' D s hs h_step_7159
  · exact h_step_26086.trans (hy ▸ h_step_12382)

end AuxNs3019.AuxNs6255
