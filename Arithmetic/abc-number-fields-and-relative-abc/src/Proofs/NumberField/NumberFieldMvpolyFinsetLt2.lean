import Proofs.NumberField.NumberFieldPlaceMvpoly133
import Proofs.NumberField.NumberFieldFinrankLogLe25

noncomputable section
namespace aux_sym_5167.AuxNs108
open MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.One aux_sym_5167.aux_sym_10058
  aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_4157 (ht finrankIdealLogDef_6)

theorem aux_lt_lem_119 (d n L : ℕ) : L < auxDef_7008 d n L :=
  Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ (by positivity))

theorem aux_le_lem_4260 (d n : ℕ) : ∀ s L, L ≤ (fun L => auxDef_7008 d n L + d + 3)^[s] L
  | 0, _ => le_rfl
  | s + 1, L => by
    rw [Function.iterate_succ_apply]
    exact (by have := aux_lt_lem_119 d n L; omega : L ≤ auxDef_7008 d n L + d + 3).trans
        (aux_le_lem_4260 d n s _)

theorem aux_le_lem_1057 (m d : ℕ) : (2 ^ 2 ^ m + 2) ^ (d + 3) ≤ 2 ^ 2 ^ (m + d + 3) := by
  have h0 : 2 ≤ 2 ^ 2 ^ m := Nat.le_self_pow (by positivity) 2
  have h1 : 2 ^ 2 ^ m + 2 ≤ 2 ^ (2 ^ m + 1) := by rw [pow_succ]; omega
  have h2 : (2 ^ m + 1) * (d + 3) ≤ 2 ^ (m + d + 3) := by
    have a : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
    have b : d + 3 ≤ 2 ^ (d + 2) := Nat.lt_two_pow_self
    calc _ ≤ 2 ^ (m + 1) * 2 ^ (d + 2) := Nat.mul_le_mul a b
      _ = _ := by rw [← pow_add]; congr 1; omega
  calc _ ≤ (2 ^ (2 ^ m + 1)) ^ (d + 3) := Nat.pow_le_pow_left h1 _
    _ = 2 ^ ((2 ^ m + 1) * (d + 3)) := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right two_pos h2

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem aux_lem_11554 {σ : Type} {r g g' : ℕ} {𝓛 : AuxNs455 σ r} (hg : g ≤ g') (h : 𝓛.AuxNs32 g) :
    𝓛.AuxNs32 g' :=
  ⟨h.1.trans hg, fun i => aux_sym_6714 hg (h.2.1 i), fun i => aux_sym_6714 hg (h.2.2 i)⟩

def auxDef_4 (d : ℕ) : AuxNs455 (Fin d) 0 where
  γ := Empty
  c := Empty.elim
  s := d
  e := Function.Embedding.refl _
  R := fun _ => 0
  ρ := Fin.elim0

theorem aux_lem_5217 (d g : ℕ) : (auxDef_4 d).AuxNs32 g :=
  ⟨by
    have : IsEmpty (auxDef_4 d).γ := (inferInstance : IsEmpty Empty)
    rw [Fintype.card_eq_zero]; exact Nat.zero_le g,
    fun _ => ⟨by simp [auxDef_4], by simp [auxDef_4]⟩, fun i => i.elim0⟩

theorem aux_lem_22773 {k : Type} [Field k] (d : ℕ) (c : (auxDef_4 d).γ → k) (a : Fin d → k) :
    auxDef_13735 (auxDef_4 d) c a :=
  ⟨fun i hi => (hi (Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩)).elim,
    fun _ aux_sym_6589 _ => funext fun l => aux_sym_6589 l (Finset.mem_map.2 ⟨l, Finset.mem_univ _, rfl⟩)⟩

theorem eq_of_number_field_lem_29 {k : Type} [Field k] [NumberField k] (d : ℕ) (c : (auxDef_4 d).γ → k) :
    aux_decl_136 c = 1 := by
  have : IsEmpty (auxDef_4 d).γ := (inferInstance : IsEmpty Empty)
  simp [aux_decl_136]

theorem aux_le_lem_3297 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem aux_le_lem_10534 (T g d : ℕ) (hg : 1 ≤ g) : 2 * T ≤ (2 * (g + 1) ^ d * T + 2) ^ g := by
  have h1 : 1 ≤ (g + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 * T ≤ 2 * (g + 1) ^ d * T := by nlinarith
  calc 2 * T ≤ 2 * (g + 1) ^ d * T + 2 := by omega
    _ ≤ _ := Nat.le_self_pow (by omega) _

theorem aux_le_lem_8531 {T g d : ℕ} {hc hc' sl H : ℝ} (H0 : 0 ≤ H)
    (h' : hc' ≤ hc + ((g : ℝ) + 1) ^ d * (H / (((2 * (g + 1) ^ d * T : ℕ) : ℝ) + 1)))
    (aux_sym_5952 : 2 * ((T : ℝ) * (hc + sl)) ≤ H) : (T : ℝ) * (hc' + sl) ≤ H := by
  push_cast at h'
  have a0 : (0 : ℝ) ≤ ((g : ℝ) + 1) ^ d := by positivity
  have aux_sym_8380 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have key : (T : ℝ) * (((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1))) ≤ H / 2 := by
    have aux_sym_1531 : (0 : ℝ) < 2 * ((g : ℝ) + 1) ^ d * T + 1 := by positivity
    have q : ((g : ℝ) + 1) ^ d * T / (2 * ((g : ℝ) + 1) ^ d * T + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ aux_sym_1531]; linarith
    calc _ = ((g : ℝ) + 1) ^ d * T / (2 * ((g : ℝ) + 1) ^ d * T + 1) * H := by ring
      _ ≤ 1 / 2 * H := mul_le_mul_of_nonneg_right q H0
      _ = H / 2 := by ring
  calc (T : ℝ) * (hc' + sl)
      ≤ T * (hc + ((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1)) + sl) :=
        mul_le_mul_of_nonneg_left (by linarith) aux_sym_8380
    _ = T * (hc + sl) + T * (((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1))) := by ring
    _ ≤ H := by linarith

theorem aux_lem_4351 : AuxNs4548 := by
  intro hL hN aux_sym_5944 hC hS d n k F _ _ _ _ _ hd x₀ h0 h1
  by_contra hlt
  rw [not_le] at hlt
  have aux_sym_686 : ∀ B : ℕ, 1 ≤ numberFieldFinrankLogDef_10 B k := fun B => ((hL k).2 B).1
  have aux_sym_6578 : ∀ B B' : ℕ, B ≤ B' → numberFieldFinrankLogDef_10 B k ≤ numberFieldFinrankLogDef_10 B' k :=
      fun B B' h => ((hL k).2 B).2.2 B' h
  have H0 : 0 ≤ ht x₀ := aux_le_lem_3297 x₀
  have aux_sym_3415 : 0 ≤ finrankIdealLogDef_6 x₀ + numberFieldFinrankLogDef_102 F := add_nonneg (le_of_number_field_lem_37 x₀) (aux_le_lem_9731 F)
  have P0 : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (finrankIdealLogDef_6 x₀ + numberFieldFinrankLogDef_102 F) := mul_nonneg (by positivity) aux_sym_3415
  have S0 : 0 ≤ (auxDef_3674 d n : ℝ) * numberFieldFinrankLogDef_10 (auxDef_7309 d n) k :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith [aux_sym_686 (auxDef_7309 d n)])
  have hlt' : (1 + 1 / ((n : ℝ) + 1)) * (finrankIdealLogDef_6 x₀ + numberFieldFinrankLogDef_102 F) +
      auxDef_3674 d n * numberFieldFinrankLogDef_10 (auxDef_7309 d n) k < ht x₀ := by
    simp only [numberFieldFinrankLogDef_10, numberFieldFinrankLogDef_102]; linarith
  have hX : ht x₀ / (n + 2) ≤ aux_sym_5624 x₀ := by
    have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
    have : ((n : ℝ) + 2) / (n + 1) * (finrankIdealLogDef_6 x₀ + numberFieldFinrankLogDef_102 F) ≤ ht x₀ := by rw [← e]; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    rw [aux_sym_5624, div_le_iff₀ (by positivity)]
    linarith
  have aux_sym_10209 : ∀ (s L : ℕ) (𝓛 : AuxNs455 (Fin d) 0) (c : 𝓛.γ → k), 𝓛.s = s → d + n + 2 ≤ L →
      𝓛.AuxNs32 (2 ^ 2 ^ L) → auxDef_13735 𝓛 c (aux_sym_10132 k d x₀) →
      2 ^ 2 ^ (fun L => auxDef_7008 d n L + d + 3)^[s] L ≤ auxDef_7309 d n →
      (aux_sym_37 d n s L : ℝ) * (aux_decl_136 c + numberFieldFinrankLogDef_10 (auxDef_7309 d n) k) ≤ ht x₀ → False := by
    intro s
    induction s with
    | zero =>
      intro L 𝓛 c hs _ aux_sym_2965 hst _ aux_sym_5952
      have z := aux_sym_5944 d k d (2 ^ 2 ^ L) 𝓛 c (aux_sym_10132 k d x₀) le_rfl aux_sym_2965 hst hs
      have ch := (hC k F d x₀ hd).1
      have hc0 : 0 ≤ aux_decl_136 c := by
        unfold aux_decl_136; have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
            aux_le_lem_3297 (c i); linarith
      have : (aux_sym_217 d 3 (2 ^ 2 ^ L) : ℝ) * aux_decl_136 c ≤
          (aux_sym_37 d n 0 L : ℝ) * (aux_decl_136 c + numberFieldFinrankLogDef_10 (auxDef_7309 d n) k) := by
        rw [aux_sym_37]; exact mul_le_mul_of_nonneg_left (by linarith [aux_sym_686 (auxDef_7309 d n)])
            (Nat.cast_nonneg _)
      linarith
    | succ s ih =>
      intro L 𝓛 c hs hL aux_sym_2965 hst hE aux_sym_5952
      have hl := aux_lt_lem_119 d n L
      have aux_sym_6565 : (fun L => auxDef_7008 d n L + d + 3)^[s + 1] L =
          (fun L => auxDef_7008 d n L + d + 3)^[s] (auxDef_7008 d n L + d + 3) :=
              Function.iterate_succ_apply _ s L
      have h_step_46307 : 2 ^ 2 ^ auxDef_7008 d n L ≤ auxDef_7309 d n := by
        refine le_trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ?_)) hE
        have := aux_le_lem_4260 d n s (auxDef_7008 d n L + d + 3)
        rw [aux_sym_6565]; omega
      have hc0 : 0 ≤ aux_decl_136 c := by
        unfold aux_decl_136; have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
            aux_le_lem_3297 (c i); linarith
      have aux_sym_2105 : 0 ≤ aux_decl_136 c + numberFieldFinrankLogDef_10 (auxDef_7309 d n) k := by linarith [aux_sym_686 (auxDef_7309 d n)]
      rw [aux_sym_37] at aux_sym_5952
      have aux_sym_6704 : (((2 * (2 ^ 2 ^ auxDef_7008 d n L + 1) ^ d * aux_sym_37 d n s (auxDef_7008 d n L + d + 3) + 2) ^
          2 ^ 2 ^ auxDef_7008 d n L : ℕ) : ℝ) * (aux_decl_136 c + numberFieldFinrankLogDef_10 (2 ^ 2 ^ auxDef_7008 d n L) k) ≤
              ht x₀ :=
        le_trans (mul_le_mul_of_nonneg_left (by linarith [aux_sym_6578 _ _ h_step_46307]) (Nat.cast_nonneg _)) aux_sym_5952
      have rel := hS k F d n L (2 * (2 ^ 2 ^ auxDef_7008 d n L + 1) ^ d * aux_sym_37 d n s
          (auxDef_7008 d n L + d + 3)) x₀ 𝓛 c
        hd h0 h1 aux_sym_2965 hst (by omega) hL hX aux_sym_6704
      have h_step_14332 : 2 ^ 2 ^ L ≤ 2 ^ 2 ^ auxDef_7008 d n L :=
        Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hl.le)
      obtain ⟨h_step_9654, c', sz', st', hs', hh'⟩ := hN k d (2 ^ 2 ^ auxDef_7008 d n L) 𝓛 c (aux_sym_10132 k d x₀) _
        (aux_lem_11554 h_step_14332 aux_sym_2965) hst rel
      have aux_sym_1183 := aux_le_lem_10534 (aux_sym_37 d n s (auxDef_7008 d n L + d + 3))
          (2 ^ 2 ^ auxDef_7008 d n L) d
        Nat.one_le_two_pow
      have hJ2 : 2 * ((aux_sym_37 d n s (auxDef_7008 d n L + d + 3) : ℝ) *
          (aux_decl_136 c + numberFieldFinrankLogDef_10 (auxDef_7309 d n) k)) ≤
          ht x₀ := by
        rw [← mul_assoc]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ aux_sym_2105) aux_sym_5952
        exact_mod_cast aux_sym_1183
      refine ih (auxDef_7008 d n L + d + 3) h_step_9654 c' (by omega) (by omega)
        (aux_lem_11554 (aux_le_lem_1057 _ _) sz') st' (aux_sym_6565 ▸ hE) (aux_le_lem_8531 H0 hh' hJ2)
  refine aux_sym_10209 d (d + n + 2) (auxDef_4 d) (fun i => Empty.elim i) rfl le_rfl (aux_lem_5217 _ _)
      (aux_lem_22773 _ _ _)
    le_rfl ?_
  rw [eq_of_number_field_lem_29]
  have hF : (auxDef_3674 d n : ℝ) = 2 * aux_sym_37 d n d (d + n + 2) := by
    rw [auxDef_3674]; push_cast; ring
  have aux_sym_1305 : (0 : ℝ) ≤ aux_sym_37 d n d (d + n + 2) := Nat.cast_nonneg _
  have := aux_sym_686 (auxDef_7309 d n)
  calc (aux_sym_37 d n d (d + n + 2) : ℝ) * (1 + numberFieldFinrankLogDef_10 (auxDef_7309 d n) k)
      ≤ aux_sym_37 d n d (d + n + 2) * (2 * numberFieldFinrankLogDef_10 (auxDef_7309 d n) k) :=
          mul_le_mul_of_nonneg_left (by linarith) aux_sym_1305
    _ = auxDef_3674 d n * numberFieldFinrankLogDef_10 (auxDef_7309 d n) k := by rw [hF]; ring
    _ ≤ ht x₀ := by linarith

end aux_sym_5167.AuxNs108

end

namespace aux_sym_5167.AuxNs108
open aux_sym_5167.One aux_sym_5167.V.AuxNs391
open aux_sym_4157 (aux_sym_8097)

theorem aux_le_lem_551 {d n L : ℕ} (hL : d + 2 ≤ L) :
    auxDef_7008 d n L + d + 3 ≤ (d + 3).factorial ^ 76 * (n + 2) * L := by
  have aux_sym_2362 : 6 ≤ (d + 3).factorial := Nat.factorial_le (by omega : 3 ≤ d + 3)
  have fd : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
  rw [auxDef_7008, auxDef_4408, aux_sym_471]
  generalize (d + 3).factorial = f at aux_sym_2362 fd
  have h1 : (f ^ 6) ^ 3 + 1 ≤ f ^ 19 := by
    have : 0 < f ^ 18 := by positivity
    rw [show (f ^ 6) ^ 3 = f ^ 18 by ring, pow_succ f 18]
    nlinarith [Nat.mul_le_mul_left (f ^ 18) aux_sym_2362]
  have h2 : 10 ^ 12 * 2 * 15 ≤ f ^ 18 := le_trans (by norm_num) (Nat.pow_le_pow_left aux_sym_2362 18)
  have h3 : 1 ≤ (f ^ 19) ^ 3 * (n + 2) * L :=
      Nat.mul_pos (Nat.mul_pos (by positivity) (by omega)) (by omega)
  have h4 : f ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) := by
    have : f ≤ f ^ 18 := Nat.le_self_pow (by norm_num) f
    nlinarith [Nat.mul_le_mul_left (f ^ 18) h3]
  have hk : 10 ^ 12 * ((f ^ 6) ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) ≤
      10 ^ 12 * (f ^ 19) ^ 3 * (2 * (n + 2)) * (14 * L) := by gcongr; omega
  calc _ ≤ 10 ^ 12 * (f ^ 19) ^ 3 * (2 * (n + 2)) * (14 * L) + f := by omega
    _ ≤ 10 ^ 12 * 2 * 15 * ((f ^ 19) ^ 3 * (n + 2) * L) + f := by nlinarith
    _ ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) + f := by gcongr
    _ ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) * f := by nlinarith
    _ = _ := by ring

theorem aux_lt_lem_131 (d n L : ℕ) : L < auxDef_7008 d n L :=
  le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))

theorem aux_le_lem_6762 (d n s : ℕ) : ∀ L, L ≤ (fun L => auxDef_7008 d n L + d + 3)^[s] L := by
  induction s with
  | zero => exact fun L => le_rfl
  | succ s ih =>
    intro L
    rw [Function.iterate_succ_apply]
    exact le_trans (by have := aux_lt_lem_131 d n L; omega) (ih _)

theorem aux_le_lem_7486 (d n s : ℕ) : ∀ L, d + 2 ≤ L →
    (fun L => auxDef_7008 d n L + d + 3)^[s] L ≤ ((d + 3).factorial ^ 76 * (n + 2)) ^ s * L := by
  induction s with
  | zero => intro L _; simp
  | succ s ih =>
    intro L hL
    rw [Function.iterate_succ_apply, pow_succ, mul_assoc]
    exact (ih _ (by omega)).trans (Nat.mul_le_mul_left _ (aux_le_lem_551 hL))

theorem aux_le_lem_2243 (aux_sym_8186 : auxDef_8382) {d L : ℕ} (hL : d + 2 ≤ L) :
    aux_sym_217 d 3 (2 ^ 2 ^ L) ≤ 2 ^ 2 ^ 2 ^ (L + 13) := by
  have h0 : aux_sym_217 d 3 (2 ^ 2 ^ L) ≤ (d + 2 ^ 2 ^ L + 2) ^ (d + 11) ^ (2 * 9 ^ 3) :=
      (aux_sym_8186 d).2.1 (9 ^ 3) _
  have aux_sym_9303 : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
  have hb : 2 ^ L ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le
  have hd : d + 11 ≤ 2 ^ (d + 4) := by
    have : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  have hbase : d + 2 ^ 2 ^ L + 2 ≤ 2 ^ (2 ^ L + 1) := by
    rw [pow_succ]
    omega
  have aux_sym_4200 : (2 ^ L + 1) * 2 ^ ((d + 4) * (2 * 9 ^ 3)) ≤ 2 ^ 2 ^ (L + 13) := by
    have h13 : 2 ^ (L + 13) = 2 ^ L * 8192 := by rw [pow_add]; norm_num
    calc _ ≤ 2 ^ (L + 1) * 2 ^ ((d + 4) * (2 * 9 ^ 3)) := by
          gcongr
          rw [pow_succ]
          have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
          omega
      _ = 2 ^ (L + 1 + (d + 4) * (2 * 9 ^ 3)) := by rw [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [h13]; norm_num; omega)
  refine h0.trans ?_
  calc _ ≤ (2 ^ (2 ^ L + 1)) ^ (d + 11) ^ (2 * 9 ^ 3) := Nat.pow_le_pow_left hbase _
    _ ≤ (2 ^ (2 ^ L + 1)) ^ (2 ^ (d + 4)) ^ (2 * 9 ^ 3) :=
        Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_left hd _)
    _ = 2 ^ ((2 ^ L + 1) * 2 ^ ((d + 4) * (2 * 9 ^ 3))) := by rw [← pow_mul, ← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right two_pos aux_sym_4200

theorem aux_le_lem_7735 (aux_sym_8186 : auxDef_8382) (d n s : ℕ) : ∀ L, d + 2 ≤ L →
    aux_sym_37 d n s L ≤ 2 ^ 2 ^ 2 ^ ((fun L => auxDef_7008 d n L + d + 3)^[s] L + s + 13) := by
  induction s with
  | zero =>
    intro L hL
    rw [aux_sym_37, Function.iterate_zero_apply, add_zero]
    exact aux_le_lem_2243 aux_sym_8186 hL
  | succ s ih =>
    intro L hL
    have h₁ := ih (auxDef_7008 d n L + d + 3) (by omega)
    have h₂ := aux_le_lem_6762 d n s (auxDef_7008 d n L + d + 3)
    rw [aux_sym_37, Function.iterate_succ_apply, show ∀ X, X + (s + 1) + 13 =
        X + s + 13 + 1 from fun X => by ring]
    generalize (fun L => auxDef_7008 d n L + d + 3)^[s] (auxDef_7008 d n L + d + 3) = X at h₁ h₂ ⊢
    generalize aux_sym_37 d n s (auxDef_7008 d n L + d + 3) = F at h₁
    generalize auxDef_7008 d n L = S at h₂ ⊢
    have hE : S + d + 16 ≤ X + s + 13 := by omega
    generalize X + s + 13 = E at h₁ hE ⊢
    have hS : 2 ^ S < 2 ^ E := Nat.pow_lt_pow_right one_lt_two (by omega)
    have hd : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    have hS1 : 1 ≤ 2 ^ S := Nat.one_le_two_pow
    have hP : (2 ^ S + 1) * d + 2 ≤ 2 ^ E := by
      have h : 2 ^ (S + 1 + d) ≤ 2 ^ E := Nat.pow_le_pow_right two_pos (by omega)
      rw [pow_add, pow_succ] at h
      nlinarith [Nat.mul_le_mul_left (2 ^ S) hd]
    have h_step_52749 : E < 2 ^ E := Nat.lt_two_pow_self
    rw [pow_succ 2 E]
    generalize 2 ^ E = G at h₁ hS hP h_step_52749 ⊢
    have hb : (2 ^ 2 ^ S + 1) ^ d ≤ 2 ^ ((2 ^ S + 1) * d) := by
      rw [pow_mul]
      refine Nat.pow_le_pow_left ?_ d
      have : 1 ≤ 2 ^ 2 ^ S := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    have h_step_15831 : (2 ^ S + 1) * d + 2 ≤ 2 ^ G := hP.trans Nat.lt_two_pow_self.le
    have aux_sym_7472 : 2 * (2 ^ 2 ^ S + 1) ^ d * F + 2 ≤ 2 ^ 2 ^ (G + 1) := by
      have hpos : 1 ≤ 2 ^ ((2 ^ S + 1) * d) * 2 ^ 2 ^ G := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc _ ≤ 2 * 2 ^ ((2 ^ S + 1) * d) * 2 ^ 2 ^ G + 2 := by gcongr
        _ ≤ 2 ^ ((2 ^ S + 1) * d) * 2 ^ 2 ^ G * 2 ^ 2 := by nlinarith
        _ = 2 ^ ((2 ^ S + 1) * d + 2 + 2 ^ G) := by rw [pow_add, pow_add]; ring
        _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [pow_succ]; omega)
    calc _ ≤ (2 ^ 2 ^ (G + 1)) ^ 2 ^ 2 ^ S := Nat.pow_le_pow_left aux_sym_7472 _
      _ = 2 ^ 2 ^ (G + 1 + 2 ^ S) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))

theorem aux_lem_16315 : auxDef_3511 := fun aux_sym_8186 d n => by
  have hF := aux_le_lem_7735 aux_sym_8186 d n d (d + n + 2) (by omega)
  have hI := aux_le_lem_7486 d n d (d + n + 2) (by omega)
  have hB : ((d + 3).factorial ^ 76 * (n + 2)) ^ d * (d + n + 2) + d + 13 <
      (d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1) := by
    have aux_sym_2362 : 6 ≤ (d + 3).factorial := Nat.factorial_le (by omega : 3 ≤ d + 3)
    have fd : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
    generalize (d + 3).factorial = g at aux_sym_2362 fd
    have aux_sym_6713 : 0 < g := by omega
    have aux_sym_2105 : 0 < (g ^ 76 * (n + 2)) ^ d := pow_pos (Nat.mul_pos (pow_pos aux_sym_6713 _) (by omega)) _
    have gg : 6 * g ≤ g * g := Nat.mul_le_mul_right g aux_sym_2362
    have aux_sym_10007 : n ≤ g * g * n := Nat.le_mul_of_pos_left n (Nat.mul_pos aux_sym_6713 aux_sym_6713)
    calc _ ≤ (g ^ 76 * (n + 2)) ^ d * (d + n + 2 + d + 13) := by nlinarith
      _ < (g ^ 76 * (n + 2)) ^ d * (g * g * (n + 2)) := Nat.mul_lt_mul_of_pos_left (by nlinarith) aux_sym_2105
      _ = g ^ (76 * d + 2) * (n + 2) ^ (d + 1) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right aux_sym_6713 (by omega))
  generalize (d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1) = B at hB
  refine ⟨?_, ?_⟩
  · show 2 * aux_sym_37 d n d (d + n + 2) ≤ 2 ^ 2 ^ 2 ^ B
    generalize (fun L => auxDef_7008 d n L + d + 3)^[d] (d + n + 2) = X at hF hI
    have h : 2 ^ 2 ^ (X + d + 13) < 2 ^ 2 ^ B :=
      Nat.pow_lt_pow_right one_lt_two (Nat.pow_lt_pow_right one_lt_two (by omega))
    calc _ ≤ 2 * 2 ^ 2 ^ 2 ^ (X + d + 13) := by gcongr
      _ = 2 ^ (2 ^ 2 ^ (X + d + 13) + 1) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos h
  · show 2 ^ 2 ^ ((fun L => auxDef_7008 d n L + d + 3)^[d] (d + n + 2)) ≤ 2 ^ 2 ^ B
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))

end aux_sym_5167.AuxNs108
