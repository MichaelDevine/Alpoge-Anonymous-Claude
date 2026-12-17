module
public import Proofs.Matrix.MatrixNormFinsetDefs2
import Proofs.Matrix.MatrixSubmoduleLinearMap50

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs3990
open Finset aux_sym_10366 Classical
open Fintype (card)
noncomputable section

lemma sum_le_of_card_lem_11 {ι : Type} [Fintype ι] {D a b : ℕ} {f : ι → aux_sym_7418} (ha : card ι ≤ 2 ^ a)
    (hb : ∀ i, aux_sym_2804 D (f i) ≤ 2 ^ b) : aux_sym_2804 D (∑ i, f i) ≤ 2 ^ (a + b) := by
  exact (sum_le_of_finset_lem_74 _ _).trans (sum_le_of_card_lem_5 ha hb)

lemma card_prod_le_lem {ι : Type} [Fintype ι] {D b : ℕ} {f : ι → aux_sym_7418} (hb : ∀ i, aux_sym_2804 D (f i) ≤ 2 ^ b) :
    aux_sym_2804 D (∏ i, f i) ≤ 2 ^ (card ι * b) := by
  calc aux_sym_2804 D (∏ i, f i) ≤ ∏ i, aux_sym_2804 D (f i) := prod_le_of_finset_lem_17 _ _
    _ ≤ ∏ _i : ι, (2 : ℝ) ^ b := prod_le_prod₀ (fun i _ => aux_sym_6881 _ _) fun i _ => hb i
    _ = 2 ^ (card ι * b) := by rw [prod_const, card_univ, ← pow_mul, mul_comm]

lemma aux_le_lem_2103 {D a b : ℕ} {u v : aux_sym_7418} (hu : aux_sym_2804 D u ≤ 2 ^ a) (aux_sym_6589 : aux_sym_2804 D v ≤ 2 ^ b) :
    aux_sym_2804 D (u * v) ≤ 2 ^ (a + b) := by
  exact AuxNs385.aux_le_lem_2103 hu aux_sym_6589

lemma aux_le_lem_9868 {D a : ℕ} {u v : aux_sym_7418} (hu : aux_sym_2804 D u ≤ 2 ^ a) (aux_sym_6589 : AuxNs5954 v) : aux_sym_2804 D (u * v) ≤ 2 ^ a := by
  exact aux_le_lem_1846.trans (by simpa using mul_le_mul hu aux_sym_6589.aux_sym_9458 (aux_sym_6881 _ _) (by positivity))

lemma aux_le_lem_7731 {D a b : ℕ} {u : aux_sym_7418} (hu : aux_sym_2804 D u ≤ 2 ^ a) (h : a ≤ b) : aux_sym_2804 D u ≤ 2 ^ b := by
  exact hu.trans (pow_le_pow_right₀ (by norm_num) h)

lemma aux_le_lem_4156 {D a : ℕ} {u : aux_sym_7418} (hu : AuxNs5954 u) : aux_sym_2804 D u ≤ 2 ^ a := by
  exact hu.aux_sym_9458.trans (one_le_pow₀ (by norm_num))

def aux_decl_134 (h : ℕ) : aux_sym_7418 := aux_sym_6377 (Finsupp.single 0 (h : ℤ))

lemma aux_lem_6648 (h : ℕ) : AuxNs6840 0 1 (aux_decl_134 h) := by
  refine aux_lem_16470 fun j hj => ?_
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hj)]
  simp

lemma aux_le_lem_1133 {D : ℕ} (hD : 0 < D) (h : ℕ) : aux_sym_2804 D (aux_decl_134 h) ≤ 2 ^ (h / D + 1) := by
  have hl : aux_sym_272 (Finsupp.single 0 (h : ℤ)) = h := by simp [aux_sym_272, Finsupp.sum_single_index]
  rw [aux_decl_134, aux_eq_lem_7503, hl, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  rw [div_le_iff₀ (by exact_mod_cast hD)]
  exact_mod_cast (Nat.lt_mul_div_succ h hD).le.trans_eq (mul_comm _ _)

section line
variable {Γ aux_sym_4990 O T aux_sym_1614 aux_sym_9040 : Type} [Fintype Γ] [Fintype aux_sym_4990] {B : ℕ} (e : Fin B → (aux_sym_4990 ≃ O × T))
  {Ll : Γ → aux_sym_1614 → aux_sym_4990 → aux_sym_7418} {Lr : Γ → aux_sym_9040 → aux_sym_4990 → aux_sym_7418} {aux_sym_9224 : Fin B → Γ × O × O → T → T → aux_sym_7418}

lemma aux_eq_lem_15634 (w : aux_sym_7418) (xl : aux_sym_1614) (aux_sym_9032 : aux_sym_9040) :
    w * aux_sym_215 e Ll Lr aux_sym_9224 xl aux_sym_9032 = aux_sym_215 e (fun γ x s => w * Ll γ x s) Lr aux_sym_9224 xl aux_sym_9032 := by
  simp only [aux_sym_215, mul_sum, mul_assoc]

lemma aux_lem_10358 {i : ℕ} (e1 : ∀ γ x s, AuxNs6840 0 i (Ll γ x s)) (e2 : ∀ γ x s, AuxNs6840 0 i (Lr γ x s))
    (aux_sym_7858 : ∀ j z a b, AuxNs6840 0 i (aux_sym_9224 j z a b)) (xl : aux_sym_1614) (aux_sym_9032 : aux_sym_9040) : AuxNs6840 0 i (aux_sym_215 e Ll Lr aux_sym_9224 xl aux_sym_9032) := by
  exact AuxNs6840.aux_sym_39 fun γ _ => AuxNs6840.aux_sym_39 fun sg _ => (AuxNs6840.mul (e1 _ _ _) (e2 _ _ _)).mul (AuxNs6840.aux_decl_100 fun c _ => aux_sym_7858 _ _ _ _)

lemma le_of_card_lem_3 {D m g : ℕ} (n1 : ∀ γ x s, aux_sym_2804 D (Ll γ x s) ≤ 2 ^ m) (aux_sym_6544 : ∀ γ x s, aux_sym_2804 D (Lr γ x s) ≤ 2 ^ m)
    (aux_sym_1186 : ∀ j z a b, aux_sym_2804 D (aux_sym_9224 j z a b) ≤ 2 ^ m) (hΓ : card Γ ≤ 2 ^ g) (hS : card aux_sym_4990 ≤ 2 ^ g) (xl : aux_sym_1614) (aux_sym_9032 : aux_sym_9040) :
    aux_sym_2804 D (aux_sym_215 e Ll Lr aux_sym_9224 xl aux_sym_9032) ≤ 2 ^ ((B + 2) * (g + m)) := by
  have ht : ∀ γ (sg : Fin (B + 1) → aux_sym_4990), aux_sym_2804 D (Ll γ xl (sg 0) * Lr γ aux_sym_9032 (sg (.last B)) *
      ∏ c, aux_sym_9224 c (γ, (e c (sg c.castSucc)).1, (e c (sg c.succ)).1) (e c (sg c.castSucc)).2 (e c (sg c.succ)).2) ≤
      2 ^ (m + m + B * m) := fun γ sg => by
    refine (aux_le_lem_2103 (aux_le_lem_2103 (n1 _ _ _) (aux_sym_6544 _ _ _)) (card_prod_le_lem fun c => aux_sym_1186 c _ _ _)).trans_eq ?_
    simp
  have hsg : card (Fin (B + 1) → aux_sym_4990) ≤ 2 ^ (g * (B + 1)) := by
    have h1 : card (Fin (B + 1) → aux_sym_4990) = card aux_sym_4990 ^ card (Fin (B + 1)) := by
      convert Fintype.card_fun (α := Fin (B + 1)) (β := aux_sym_4990)
    rw [h1, Fintype.card_fin, pow_mul]
    exact Nat.pow_le_pow_left hS _
  refine (sum_le_of_card_lem_11 hΓ fun γ => sum_le_of_card_lem_11 hsg fun sg => ht γ sg).trans_eq ?_
  congr 1
  ring
end line

section rw
variable {aux_sym_2504 : Frame} {h i k c : ℕ} {Z Z' T : Type} [Fintype Z] [Fintype Z'] [Fintype T]

lemma aux_lem_21424 {Φ Φ' : Z → T → T → aux_sym_7418} (H : aux_sym_4500 aux_sym_2504 h i k c Φ Φ') (r : Z' → Z) :
    aux_sym_4500 aux_sym_2504 h i k c (fun z => Φ (r z)) fun z => Φ' (r z) := by
  have H' := H.aux_sym_234 (m := 0) (T' := Unit) (A := Unit) (fun _ _ _ _ => 1) (fun z _ _ _ => r z)
    (fun _ _ _ _ => AuxNs5954.aux_sym_62.aux_sym_2) fun _ _ _ => by simp
  exact (H'.aux_lem_512 (Equiv.punitProd T).symm).congr (fun _ _ _ => by simp) fun _ _ _ => by simp

lemma aux_eq_lem_7195 {f f' : Z → aux_sym_7418} (H : aux_sym_4500 aux_sym_2504 h i k c (fun z (_ _ : Unit) => f z) fun z _ _ => f' z) :
    aux_sym_4500 aux_sym_2504 h i k c (fun z (a b : T) => f z * aux_sym_294 (a = b)) fun z a b => f' z * aux_sym_294 (a = b) := by
  have H' := H.aux_sym_234 (m := 0) (T' := T) (A := Unit) (fun _ a b _ => aux_sym_294 (a = b)) (fun z _ _ _ => z)
    (fun _ _ _ _ => (AuxNs5954.aux_sym_294 _).aux_sym_2) fun _ _ _ => by simpa using aux_le_lem_3759 _
  exact (H'.aux_lem_512 (Equiv.prodPUnit T).symm).congr (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]
end rw

lemma le_of_matrix_lem_139 {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma aux_le_lem_4595 (aux_sym_2504 : Frame) (h : ℕ) {i j : ℕ} (hij : i ≤ j) : aux_sym_2504.ρ h i ≤ aux_sym_2504.ρ h j := by
  exact aux_sym_2504.aux_le_lem_8950 h hij

lemma matrix_le_lem_23 {X : Type} [Fintype X] {s h k₀ k₁ k₂ r : ℕ} {ρ₁ ρ₂ : ℝ} {A₁ A₂ A₃ A₄ : X → X → ℚ}
    (h₀ : ∀ x y, AuxNs1940 (2 * k₀ / 2 ^ s) (aux_sym_294 (x = y) / 2 + A₄ x y) (A₁ x y)) (h₁ : aux_sym_7087 s h k₁ ρ₁ A₁ A₂)
    (h₂ : ∀ x y, AuxNs1940 (1 / 2 ^ s) (A₂ x y) (A₃ x y)) (h₃ : aux_sym_7087 s h k₂ ρ₂ A₃ A₄) (hr : k₀ + k₁ + 1 + k₂ ≤ r) :
    ∃ A : Matrix X X ℚ, (A.rank : ℝ) ≤ ρ₁ + ρ₂ ∧ (∀ x y, |A x y| ≤ 2 ^ (h + 1 + r)) ∧
      ∀ x y, AuxNs1940 (2 * r / 2 ^ s) (aux_sym_294 (x = y) / 2) (A x y) := by
  obtain ⟨D₁, hr₁, hb₁, hc₁⟩ := h₁
  obtain ⟨D₂, hr₂, hb₂, hc₂⟩ := h₃
  refine ⟨D₁ + D₂, ?_, fun x y => ?_, fun x y => ?_⟩
  · calc ((D₁ + D₂).rank : ℝ) ≤ D₁.rank + D₂.rank := by exact_mod_cast le_of_matrix_lem_139 D₁ D₂
      _ ≤ ρ₁ + ρ₂ := add_le_add hr₁ hr₂
  · have hk : k₁ + k₂ ≤ 2 ^ r := by have := @Nat.lt_two_pow_self r; omega
    calc |(D₁ + D₂) x y| ≤ |D₁ x y| + |D₂ x y| := abs_add_le _ _
      _ ≤ k₁ * 2 ^ (h + 1) + k₂ * 2 ^ (h + 1) := add_le_add (hb₁ x y) (hb₂ x y)
      _ = ((k₁ + k₂ : ℕ) : ℚ) * 2 ^ (h + 1) := by push_cast; ring
      _ ≤ ((2 ^ r : ℕ) : ℚ) * 2 ^ (h + 1) := by gcongr
      _ = 2 ^ (h + 1 + r) := by push_cast; rw [← pow_add, add_comm r]
  · have c := (((h₀ x y).trans (hc₁ x y)).trans ((h₂ x y).aux_lem_506 (D₁ x y))).trans
      ((hc₂ x y).aux_lem_506 (D₁ x y))
    have c' := c.aux_lem_506 (-A₄ x y)
    rw [show aux_sym_294 (x = y) / 2 + A₄ x y + -A₄ x y = aux_sym_294 (x = y) / 2 by ring,
      show A₄ x y + D₂ x y + D₁ x y + -A₄ x y = (D₁ + D₂) x y by rw [Matrix.add_apply]; ring] at c'
    refine c'.mono ?_
    rw [← add_div, ← add_div, ← add_div]
    gcongr
    exact_mod_cast (by omega : 2 * k₀ + 2 * k₁ + 1 + 2 * k₂ ≤ 2 * r)

lemma of_matrix_card_lem_3 {X : Type} [Fintype X] [Nonempty X] {s h r n R Δ : ℕ} (hX : card X = 2 ^ n) (A : Matrix X X ℚ)
    (hA : (A.rank : ℝ) ≤ R * card X / 2 ^ Δ) (ha : ∀ x y, |A x y| ≤ 2 ^ (h + 1 + r))
    (hc : ∀ x y, AuxNs1940 (2 * r / 2 ^ s) (aux_sym_294 (x = y) / 2) (A x y)) (acc : 64 * r * 2 ^ n ≤ 2 ^ s)
    (aux_sym_5421 : R * (h + r + n + 9) < 2 ^ Δ) : False := by
  have hc' : ∀ x y, AuxNs1940 (1 / (16 * card X)) (aux_sym_294 (x = y) / 2) (A x y) := by
    refine fun x y => (hc x y).mono ?_
    have hacc : (64 * r * 2 ^ n : ℚ) ≤ 2 ^ s := by exact_mod_cast acc
    rw [hX, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [(by positivity : (0 : ℚ) ≤ r * 2 ^ n)]
  have key := log_card_le_of_matrix_lem_13 A ha hc'
  rw [hX, Nat.log_pow (by norm_num), show h + 1 + r + n + 8 = h + r + n + 9 by omega] at key
  have aux_sym_5336 : (2 : ℝ) ^ n ≤ A.rank * ((h + r + n + 9 : ℕ) : ℝ) := by exact_mod_cast key
  rw [hX] at hA
  push_cast at hA aux_sym_5336
  have hg : ((R * (h + r + n + 9) : ℕ) : ℝ) < 2 ^ Δ := by exact_mod_cast aux_sym_5421
  push_cast at hg
  have aux_sym_5555 := aux_sym_5336.trans (mul_le_mul_of_nonneg_right hA (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at aux_sym_5555
  have : (2 : ℝ) ^ n * 2 ^ Δ < 2 ^ n * 2 ^ Δ := by
    calc (2 : ℝ) ^ n * 2 ^ Δ ≤ R * 2 ^ n * (h + r + n + 9) := aux_sym_5555
      _ = 2 ^ n * (R * (h + r + n + 9)) := by ring
      _ < 2 ^ n * 2 ^ Δ := mul_lt_mul_of_pos_left hg (by positivity)
  exact lt_irrefl _ this

end
end aux_sym_4249.AuxNs385.AuxNs3990
