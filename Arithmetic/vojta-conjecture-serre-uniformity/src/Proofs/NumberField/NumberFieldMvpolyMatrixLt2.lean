import Proofs.NumberField.NumberFieldMvpolySubfield
import Proofs.NumberField.NumberFieldPlaceNormLe2

noncomputable section
namespace aux_sym_5167.AuxNs5494
open aux_sym_4157 NumberField MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1303 aux_sym_5167.AuxNs890 aux_sym_5167.aux_sym_6159 Real
open aux_sym_5167.AuxNs416 Height
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270)

namespace AuxNs2222

private theorem aux_lt_lem_1338 (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

private theorem aux_sym_7553 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

private theorem aux_eq_lem_11807 (x : ℕ) : aux_sym_8097 2 x = 2 ^ 2 ^ x := rfl

private theorem aux_le_lem_2697 (g : ℕ) : g + 1 ≤ depth g := by
  have h : g + 1 ≤ 10 ^ 24 * (g + 2) ^ 2 := by
    have h1 : g + 1 ≤ (g + 2) ^ 2 := by nlinarith
    exact h1.trans (Nat.le_mul_of_pos_left _ (by positivity))
  rw [depth, aux_eq_lem_11807]
  generalize 10 ^ 24 * (g + 2) ^ 2 = y at h
  exact h.trans ((aux_lt_lem_1338 y).le.trans (aux_lt_lem_1338 _).le)

private theorem aux_le_lem_10092 (g : ℕ) : g ≤ size (depth g) := by
  have h := aux_le_lem_2697 g
  unfold size
  generalize depth g = D at h ⊢
  exact (by omega : g ≤ D).trans ((aux_lt_lem_1338 D).le.trans (aux_lt_lem_1338 _).le)

private theorem aux_le_lem_2425 (D c : ℕ) (hc : 1 ≤ c) : D + c ^ 3 ≤ 2 ^ (2 ^ 2 ^ (D + c ^ 2) + 1) := by
  have aux_sym_514 : c ≤ c ^ 2 := by nlinarith
  have h_step_3241 : D ≤ D * c := Nat.le_mul_of_pos_right _ hc
  have h0 : D + c ^ 3 ≤ (D + c ^ 2) * c := by nlinarith
  generalize hm : D + c ^ 2 = m at h0
  have h1 : D + c ^ 3 ≤ m * m := h0.trans (Nat.mul_le_mul_left _ (by omega))
  have h2 : m * m < 2 ^ (m + m) := by rw [pow_add]; exact Nat.mul_self_lt_mul_self (aux_lt_lem_1338 m)
  have h3 : m + m ≤ 2 ^ 2 ^ m + 1 := by
    have a := aux_lt_lem_1338 m
    have b : 2 ^ (m + 1) ≤ 2 ^ 2 ^ m := Nat.pow_le_pow_right two_pos a
    rw [pow_succ] at b
    omega
  exact h1.trans (h2.le.trans (Nat.pow_le_pow_right two_pos h3))

private theorem aux_le_lem_7897 (g : ℕ) : depth g + aux_sym_4185 (g + 1) 3 ≤ aux_decl_297 g := by
  unfold aux_decl_297 aux_sym_6365 aux_sym_4185 size
  exact aux_le_lem_2425 _ _ (by omega)

private theorem aux_sym_7845 (g : ℕ) : 2 ^ (depth g + aux_sym_4185 (g + 1) 2) ≤ aux_sym_6365 g := by
  unfold aux_sym_6365 size
  exact (aux_lt_lem_1338 _).le

private theorem aux_le_lem_5395 (g n : ℕ) (hn : n ≤ g + 1) : (size (depth g) + 2) ^ (n + 3) ≤ aux_sym_6365 g := by
  unfold aux_sym_6365 size aux_sym_4185
  generalize depth g = D
  generalize hc : 1000 * (g + 1 + 1) = c
  have hS : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  have h_step_6083 : 2 ≤ 2 ^ 2 ^ D := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ 2 ^ D := Nat.pow_le_pow_right two_pos hS
  have hb : 2 ^ 2 ^ D + 2 ≤ 2 ^ (2 ^ D + 1) := by rw [pow_succ]; omega
  have aux_sym_514 : 2 * (g + 4) ≤ 2 ^ c ^ 2 := by
    have h1 : 2 * (g + 4) ≤ c := by omega
    have h2 : c ≤ c ^ 2 := by nlinarith
    exact h1.trans (h2.trans (aux_lt_lem_1338 _).le)
  calc (2 ^ 2 ^ D + 2) ^ (n + 3) ≤ (2 ^ (2 ^ D + 1)) ^ (n + 3) := Nat.pow_le_pow_left hb _
    _ = 2 ^ ((2 ^ D + 1) * (n + 3)) := by rw [← pow_mul]
    _ ≤ 2 ^ 2 ^ (D + c ^ 2) := by
      apply Nat.pow_le_pow_right two_pos
      rw [pow_add]
      calc (2 ^ D + 1) * (n + 3) ≤ (2 * 2 ^ D) * (g + 4) := Nat.mul_le_mul (by omega) (by omega)
        _ = 2 ^ D * (2 * (g + 4)) := by ring
        _ ≤ 2 ^ D * 2 ^ c ^ 2 := Nat.mul_le_mul_left _ aux_sym_514

private theorem aux_le_lem_1562 (g n : ℕ) (hn : n ≤ g + 1) : n * (size (depth g) + 1) ≤ 2 ^ aux_sym_6365 g := by
  have h := aux_le_lem_5395 g n hn
  generalize size (depth g) = s at h ⊢
  generalize aux_sym_6365 g = β at h ⊢
  have h1 : n ≤ (s + 2) ^ n := (aux_lt_lem_1338 n).le.trans (Nat.pow_le_pow_left (by omega) n)
  have h2 : s + 1 ≤ (s + 2) ^ 3 := (Nat.le_succ _).trans (Nat.le_self_pow (by norm_num) _)
  calc n * (s + 1) ≤ (s + 2) ^ n * (s + 2) ^ 3 := Nat.mul_le_mul h1 h2
    _ = (s + 2) ^ (n + 3) := (pow_add _ _ _).symm
    _ ≤ β := h
    _ ≤ 2 ^ β := (aux_lt_lem_1338 β).le

private theorem iff_of_mvpoly_lem_29 {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} : aux_sym_270 2 b P ↔ aux_sym_388 b P :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

private theorem aux_sym_6714 {σ : Type} {b b' : ℕ} (h : b ≤ b') {P : MvPolynomial σ ℤ} (hP : aux_sym_388 b P) :
    aux_sym_388 b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem aux_lem_15177 {σ K : Type} [CommRing K] {y : σ → K} {f : K} {b L : ℕ} (hb : b ≤ size L)
    (h : aux_sym_9536 b y f) : AuxNs302 2 L y f :=
  let ⟨H, hH, hB, aux_sym_6589⟩ := h
  ⟨H, hH, iff_of_mvpoly_lem_29.2 (aux_sym_6714 hb hB), aux_sym_6589⟩

private theorem aux_lem_29089 {F : Type} [Field F] (𝒢 : Germ F) {a L k : ℕ} (hs : 𝒢.s ≤ a) (h_step_4123 : a ≤ L)
    (h : ¬ 𝒢.AuxNs1374 a 2 L k) : aux_sym_6190 (size (L + aux_sym_4185 a k)) (𝒢.z.val ∘ 𝒢.T) := by
  unfold Germ.AuxNs1374 at h
  push_neg at h
  obtain ⟨H, hH, hS, aux_sym_6589⟩ := h hs h_step_4123 le_rfl
  exact ⟨H, hH, iff_of_mvpoly_lem_29.1 hS, aux_sym_6589⟩

private theorem aux_lem_19031 {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F) : w.bound 1 = 1 := by
  have h : w.norm (((1 : ℕ+) : ℕ) : F) = 1 := by
    rw [PNat.one_coe, Nat.cast_one]
    have h0 : w.norm (1 : F) ≠ 0 := fun h0 => one_ne_zero ((AuxNs1230.norm_iff_lem w 1).1 h0)
    have h1 := AuxNs1230.aux_lem_467 w 1 1
    rw [mul_one] at h1
    exact mul_left_cancel₀ h0 (h1.symm.trans (mul_one _).symm)
  simp only [aux_sym_9762.bound, h, inv_one, max_self]

private theorem aux_lem_319 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 1 = 1 := by
  unfold AuxStruct13.val
  rw [dif_pos z.A.one_mem]
  exact map_one z.φ

private theorem aux_eq_lem_843 (P : Pair) (u : Fin P.n → P.K) : aux_sym_7846 (fun i => P.aux_sym_1508 i) u = P.aux_sym_10671 u := by
  unfold aux_sym_7846 Pair.aux_sym_10671
  rw [← Matrix.det_transpose]
  rfl

private theorem aux_le_lem_4823 {F : Type} [Field F] [NumberField F] (P : Pair) (z : AuxStruct13 P.K F) (b : Fin (P.M + 1)) :
    logHeight₁ (z.val (P.x b)) ≤ logHeight (z.val ∘ P.x) := by
  rw [logHeight₁_eq_logHeight]
  have h : ![z.val (P.x b), 1] = (z.val ∘ P.x) ∘ ![b, 0] := by
    ext k
    fin_cases k
    · rfl
    · simp [P.x_zero, aux_lem_319]
  rw [h]
  exact logHeight_comp_le _ _

def aux_decl_441 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (hT : IsTranscendenceBasis ℚ (P.x ∘ T)) (hD : aux_sym_8946.auxDef_5423 P T)
    {F : Type} [Field F] (z : AuxStruct13 P.K F) (hloc : AuxNs1934.AuxNs245 z) (h_step_43002 : Subfield.closure (z.A : Set P.K) = ⊤)
    (hmem : ∀ b, P.x b ∈ z.A) : Germ F where
  K := P.K
  s := P.n
  T := P.x ∘ T
  basis := hT
  D i := P.aux_sym_1508 i
  dual i j := by
    show P.aux_sym_1508 i (P.x (T j)) = _
    rw [hD j i]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  z := z
  isLocal := hloc
  aux_sym_4111 := h_step_43002
  mem i := hmem (T i)

end AuxNs2222

open AuxNs2222 in
theorem aux_lem_2774 : AuxNs5494.AuxNs2222 := by
  intro _ hSR h_step_44540 hCe h_step_36402 e err h_step_52251 g P T h_step_34634 h_step_55255 h_step_13557 F _ _ y hy
  obtain ⟨z, h_step_19002, hzx, hloc, h_step_43002⟩ := h_step_36402 P.K F (Fin (P.M + 1)) P.x y P.intermediate_field_fld_3 hy
  let 𝒢 := aux_decl_441 P T h_step_34634.1 h_step_13557 z hloc h_step_43002 h_step_19002
  have aux_sym_1515 : 𝒢.z.val ∘ 𝒢.T = y ∘ T := funext fun i => congrFun hzx (T i)
  have hn : P.n ≤ g + 1 := h_step_34634.2.1
  have h_step_234 := aux_le_lem_2697 g
  have h_step_3241 : depth g ≤ aux_decl_297 g := (Nat.le_add_right _ _).trans (aux_le_lem_7897 g)
  by_cases h_step_49090 : 𝒢.AuxNs1374 (g + 1) 2 (depth g) 3
  swap
  · left
    obtain ⟨H, hH, hB, aux_sym_6589⟩ := aux_lem_29089 𝒢 hn h_step_234 h_step_49090
    refine ⟨H, hH, aux_sym_6714 ?_ hB, aux_sym_1515 ▸ aux_sym_6589⟩
    exact (aux_sym_7553 ((aux_le_lem_7897 g).trans (Nat.le_succ _))).trans (Nat.le_add_left _ _)
  by_cases h_step_12408 : 𝒢.AuxNs1374 (aux_decl_297 g) 2 (aux_decl_297 g) 0
  swap
  · left
    obtain ⟨H, hH, hB, aux_sym_6589⟩ := aux_lem_29089 𝒢 (hn.trans (h_step_234.trans h_step_3241)) le_rfl h_step_12408
    exact ⟨H, hH, aux_sym_6714 (Nat.le_add_left _ _) hB, aux_sym_1515 ▸ aux_sym_6589⟩
  obtain ⟨hfin, hcard⟩ := hCe P.K (Fin P.n) (size (depth g)) (P.x ∘ T) h_step_55255.2.1
  rw [Fintype.card_fin] at hcard
  have h_step_24792 := hcard.trans (Nat.pow_le_pow_right two_pos (aux_le_lem_5395 g P.n hn))
  have hreg : ∀ f, aux_sym_9536 (size (depth g)) (P.x ∘ T) f → 𝒢.aux_sym_8954 2 (depth g) f := fun f hf =>
    hSR F (Fin (P.M + 1)) 𝒢 (g + 1) 2 (depth g) P.x h_step_49090
      (fun b => ⟨h_step_19002 b, aux_lem_15177 (aux_le_lem_10092 g) (h_step_55255.2.2.1 b)⟩) P.intermediate_field_fld_3 f
      (aux_lem_15177 le_rfl hf)
  rcases h_step_52251 F 𝒢 (g + 1) (g + 1) (depth g) (aux_sym_6365 g) hfin.toFinset hn h_step_49090 (aux_sym_7845 g)
    (by have h := Set.ncard_eq_toFinset_card _ hfin; rw [h] at h_step_24792; exact h_step_24792)
    (fun u hu => hreg u ((Set.Finite.mem_toFinset hfin).1 hu)) with h_step_9502 | h_step_34781
  · left
    obtain ⟨H, hH, hB, aux_sym_6589⟩ := h_step_9502
    exact ⟨H, hH, aux_sym_6714 (Nat.le_add_right _ _) hB, aux_sym_1515 ▸ aux_sym_6589⟩
  right
  refine ⟨z, hzx, ⟨fun f hf => (hreg f hf).1, ?_, ?_⟩⟩
  · intro A B hAB hO w hw
    have hAs : A ⊆ {f | aux_sym_9536 (size (depth g)) (P.x ∘ T) f} := fun x hx => hAB x (Or.inl hx)
    have hBs : B ⊆ {f | aux_sym_9536 (size (depth g)) (P.x ∘ T) f} := fun x hx => hAB x (Or.inr hx)
    letI := (hfin.subset hAs).fintype
    letI := (hfin.subset hBs).fintype
    have h_step_54585 : Fintype.card A ≤ 2 ^ aux_sym_6365 g := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact (Set.ncard_le_ncard hAs hfin).trans h_step_24792
    have h_step_30259 : Fintype.card B ≤ 2 ^ aux_sym_6365 g := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact (Set.ncard_le_ncard hBs hfin).trans h_step_24792
    have h_step_45713 : Fintype.card A + Fintype.card B ≤ aux_decl_297 g := by
      have : aux_decl_297 g = 2 ^ aux_sym_6365 g + 2 ^ aux_sym_6365 g := by rw [aux_decl_297, pow_succ]; ring
      omega
    have h_step_24676 : ∀ x, aux_sym_9536 (size (depth g)) (P.x ∘ T) x → 𝒢.aux_sym_8954 2 (aux_decl_297 g) x := fun x hx =>
      ⟨(hreg x hx).1, aux_lem_15177 (aux_sym_7553 h_step_3241) hx⟩
    obtain ⟨j, -, hj⟩ := h_step_44540 F A B 𝒢 (aux_decl_297 g) (aux_decl_297 g) (fun x => (x : P.K)) (fun x => (x : P.K)) h_step_12408 h_step_45713
      (fun i => h_step_24676 i.1 (hAs i.2)) (fun j => h_step_24676 j.1 (hBs j.2))
      (fun O h_step_50158 => let ⟨b, hb, h1⟩ := hO O h_step_50158; ⟨⟨b, hb⟩, h1⟩) w 1
      (fun i => (hw i.1 i.2).trans (aux_lem_19031 w).ge)
    exact ⟨j.1, j.2, hj⟩
  · intro N' ℓ hℓ hw
    have hF := h_step_34781 N' ℓ hℓ fun w => by
      obtain ⟨u, ⟨hu, aux_sym_5952⟩, hle⟩ := hw w
      have hJ' : aux_sym_7846 𝒢.D u = P.aux_sym_10671 u := aux_eq_lem_843 P u
      refine ⟨u, fun i => Finset.mem_coe.2 ((Set.Finite.mem_toFinset hfin).2 (hu i)), ?_, ?_⟩
      · rw [hJ']; exact aux_sym_5952
      · rw [hJ']; exact hle
    have key : (1 / 2 ^ aux_sym_6365 g : ℝ) * ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
        1 / ((size (depth g) : ℝ) + 1) * logHeight (z.val ∘ P.x) := by
      show (1 / 2 ^ aux_sym_6365 g : ℝ) * ∑ i : Fin P.n, logHeight₁ (z.val (P.x (T i))) ≤ _
      have h_step_8519 : 0 ≤ logHeight (z.val ∘ P.x) := logHeight_nonneg _
      have hsum : ∑ i : Fin P.n, logHeight₁ (z.val (P.x (T i))) ≤ P.n * logHeight (z.val ∘ P.x) := by
        calc _ ≤ ∑ _i : Fin P.n, logHeight (z.val ∘ P.x) := Finset.sum_le_sum fun i _ => aux_le_lem_4823 P z (T i)
          _ = P.n * logHeight (z.val ∘ P.x) := by simp
      have hnb : (P.n : ℝ) * ((size (depth g) : ℝ) + 1) ≤ 2 ^ aux_sym_6365 g := by
        have h := Nat.cast_le (α := ℝ) |>.2 (aux_le_lem_1562 g P.n hn)
        rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at h
      have h2 : (0 : ℝ) < 2 ^ aux_sym_6365 g := by positivity
      have hs1 : (0 : ℝ) < (size (depth g) : ℝ) + 1 := by
        have := Nat.cast_nonneg (α := ℝ) (size (depth g))
        linarith
      calc (1 / 2 ^ aux_sym_6365 g : ℝ) * ∑ i : Fin P.n, logHeight₁ (z.val (P.x (T i)))
          ≤ 1 / 2 ^ aux_sym_6365 g * (P.n * logHeight (z.val ∘ P.x)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ 1 / ((size (depth g) : ℝ) + 1) * logHeight (z.val ∘ P.x) := by
          rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ h2 hs1]
          calc (P.n : ℝ) * logHeight (z.val ∘ P.x) * ((size (depth g) : ℝ) + 1)
              = logHeight (z.val ∘ P.x) * ((P.n : ℝ) * ((size (depth g) : ℝ) + 1)) := by ring
            _ ≤ logHeight (z.val ∘ P.x) * 2 ^ aux_sym_6365 g := mul_le_mul_of_nonneg_left hnb h_step_8519
    exact hF.trans (add_le_add (add_le_add key le_rfl) le_rfl)

end aux_sym_5167.AuxNs5494
