module

public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField19

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve

section Bounds

variable {L : Type} [Field L] {v : AbsoluteValue L ℝ}

private lemma aux_le_lem_2911 (aux_sym_6589 : IsNonarchimedean v) {a b : L} {M : ℝ} (ha : v a ≤ M)
    (hb : v b ≤ M) : v (a + b) ≤ M :=
  (aux_sym_6589 a b).trans (max_le ha hb)

private lemma aux_le_lem_9140 (aux_sym_6589 : IsNonarchimedean v) {a b : L} {M : ℝ} (ha : v a ≤ M)
    (hb : v b ≤ M) : v (a - b) ≤ M := by
  rw [sub_eq_add_neg]
  exact aux_le_lem_2911 aux_sym_6589 ha (by rwa [map_neg_eq_map])

private lemma aux_le_lem_1174 (a : L) {b : L} {M : ℝ} (ha : v a ≤ 1) (hb : v b ≤ M) :
    v (a * b) ≤ M := by
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) ha).trans hb

private lemma aux_le_lem_176 (a : L) (n : ℕ) (ha : v a ≤ 1) : v (a ^ n) ≤ 1 := by
  rw [map_pow]
  exact pow_le_one₀ (v.nonneg _) ha

private lemma aux_eq_lem_169 (aux_sym_6589 : IsNonarchimedean v) {a b : L} (h : v b < v a) :
    v (a + b) = v a := by
  refine le_antisymm ((aux_sym_6589 a b).trans (max_le le_rfl h.le)) ?_
  by_contra hlt
  rw [not_le] at hlt
  have h' := aux_sym_6589 (a + b) (-b)
  rw [add_neg_cancel_right, map_neg_eq_map] at h'
  exact absurd h' (not_le.2 (max_lt hlt h))

private lemma aux_eq_lem_152 (aux_sym_6589 : IsNonarchimedean v) {p n : ℕ} (hp : v (p : L) < 1)
    (hn : Nat.Coprime n p) : v (n : L) = 1 := by
  have hint : ∀ m : ℤ, v (m : L) ≤ 1 := fun m =>
    aux_sym_6589.apply_intCast_le_one (by simp) (by simp) (fun a => map_neg_eq_map v a)
  refine le_antisymm (aux_sym_6589.apply_natCast_le_one (by simp) (by simp)) ?_
  by_contra hlt
  rw [not_le] at hlt
  have hg := Nat.gcd_eq_gcd_ab n p
  rw [Nat.Coprime.gcd_eq_one hn] at hg
  have h_step_54951 : (1 : L) = (n : L) * (Nat.gcdA n p : L) + (p : L) * (Nat.gcdB n p : L) := by
    have h' := congrArg (Int.cast : ℤ → L) hg
    push_cast at h'
    exact h'
  have h1 : v (1 : L) < 1 := by
    rw [h_step_54951]
    refine lt_of_le_of_lt (aux_sym_6589 _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (v.nonneg _) (hint _)) hlt
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (v.nonneg _) (hint _)) hp
  simp at h1

private lemma aux_lem_1914 (aux_sym_6589 : IsNonarchimedean v) {A B X : L} (hA : v A ≤ 1)
    (hB : v B ≤ 1) (h4 : v (4 : L) = 1) (hD : v (4 * A ^ 3 + 27 * B ^ 2) = 1) :
    max (v (4 * (X ^ 3 + A * X + B))) (v (X ^ 4 - 2 * A * X ^ 2 - 8 * B * X + A ^ 2)) =
      max 1 (v X) ^ 4 := by
  have hn : ∀ n : ℕ, v (n : L) ≤ 1 := fun n => aux_sym_6589.apply_natCast_le_one (by simp) (by simp)
  have h2 : v (2 : L) ≤ 1 := by exact_mod_cast hn 2
  have h3 : v (3 : L) ≤ 1 := by exact_mod_cast hn 3
  have h5 : v (5 : L) ≤ 1 := by exact_mod_cast hn 5
  have h_step_21241 : v (8 : L) ≤ 1 := by exact_mod_cast hn 8
  have h12 : v (12 : L) ≤ 1 := by exact_mod_cast hn 12
  have h_step_17156 : v (16 : L) ≤ 1 := by exact_mod_cast hn 16
  have h_step_19903 : v (27 : L) ≤ 1 := by exact_mod_cast hn 27
  rcases le_or_gt (v X) 1 with hX | hX
  · rw [max_eq_left hX, one_pow]
    have hg : v (X ^ 3 + A * X + B) ≤ 1 :=
      aux_le_lem_2911 aux_sym_6589 (aux_le_lem_2911 aux_sym_6589 (aux_le_lem_176 X 3 hX) (aux_le_lem_1174 A hA hX)) hB
    have h_step_28395 : v (4 * (X ^ 3 + A * X + B)) ≤ 1 := aux_le_lem_1174 4 h4.le hg
    have hφ : v (X ^ 4 - 2 * A * X ^ 2 - 8 * B * X + A ^ 2) ≤ 1 :=
      aux_le_lem_2911 aux_sym_6589 (aux_le_lem_9140 aux_sym_6589 (aux_le_lem_9140 aux_sym_6589 (aux_le_lem_176 X 4 hX)
        (aux_le_lem_1174 _ (aux_le_lem_1174 2 h2 hA) (aux_le_lem_176 X 2 hX)))
        (aux_le_lem_1174 _ (aux_le_lem_1174 8 h_step_21241 hB) hX)) (aux_le_lem_176 A 2 hA)
    refine le_antisymm (max_le h_step_28395 hφ) ?_
    by_contra hlt
    rw [not_le] at hlt
    have hf : v (12 * X ^ 2 + 16 * A) ≤ 1 :=
      aux_le_lem_2911 aux_sym_6589 (aux_le_lem_1174 12 h12 (aux_le_lem_176 X 2 hX)) (aux_le_lem_1174 16 h_step_17156 hA)
    have hh : v (3 * X ^ 3 - 5 * A * X - 27 * B) ≤ 1 :=
      aux_le_lem_9140 aux_sym_6589 (aux_le_lem_9140 aux_sym_6589 (aux_le_lem_1174 3 h3 (aux_le_lem_176 X 3 hX))
        (aux_le_lem_1174 _ (aux_le_lem_1174 5 h5 hA) hX)) (aux_le_lem_1174 27 h_step_19903 hB)
    have aux_sym_8526 : 4 * (4 * A ^ 3 + 27 * B ^ 2) =
        (12 * X ^ 2 + 16 * A) * (X ^ 4 - 2 * A * X ^ 2 - 8 * B * X + A ^ 2) -
          (3 * X ^ 3 - 5 * A * X - 27 * B) * (4 * (X ^ 3 + A * X + B)) := by ring
    have h_step_41736 : v (4 * (4 * A ^ 3 + 27 * B ^ 2)) < 1 := by
      rw [aux_sym_8526, sub_eq_add_neg]
      refine lt_of_le_of_lt (aux_sym_6589 _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (v.nonneg _) hf) (lt_of_le_of_lt
          (le_max_right _ _) hlt)
      · rw [map_neg_eq_map, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (v.nonneg _) hh) (lt_of_le_of_lt
          (le_max_left _ _) hlt)
    rw [map_mul, h4, hD, one_mul] at h_step_41736
    exact lt_irrefl _ h_step_41736
  · have h_step_54353 : (0 : ℝ) ≤ v X := v.nonneg X
    rw [max_eq_right hX.le]
    have hX1 : 1 ≤ v X := hX.le
    have hX2 : v X ≤ v X ^ 2 := le_self_pow₀ hX1 (by norm_num)
    have h_step_31342 : v X ≤ v X ^ 3 := le_self_pow₀ hX1 (by norm_num)
    have h_step_26122 : (1 : ℝ) ≤ v X ^ 2 := one_le_pow₀ hX1
    have h_step_14479 : (1 : ℝ) ≤ v X ^ 3 := one_le_pow₀ hX1
    have h_step_43846 : v X ^ 2 < v X ^ 4 := pow_lt_pow_right₀ hX (by norm_num)
    have aux_sym_4030 : v X ^ 3 < v X ^ 4 := pow_lt_pow_right₀ hX (by norm_num)
    have hφ : v (X ^ 4 - 2 * A * X ^ 2 - 8 * B * X + A ^ 2) = v X ^ 4 := by
      have he : X ^ 4 - 2 * A * X ^ 2 - 8 * B * X + A ^ 2 =
          X ^ 4 + (A ^ 2 - 2 * A * X ^ 2 - 8 * B * X) := by ring
      have hr : v (A ^ 2 - 2 * A * X ^ 2 - 8 * B * X) ≤ v X ^ 2 :=
        aux_le_lem_9140 aux_sym_6589 (aux_le_lem_9140 aux_sym_6589 ((aux_le_lem_176 A 2 hA).trans h_step_26122)
          (aux_le_lem_1174 _ (aux_le_lem_1174 2 h2 hA) (by rw [map_pow])))
          (aux_le_lem_1174 _ (aux_le_lem_1174 8 h_step_21241 hB) hX2)
      rw [he, aux_eq_lem_169 aux_sym_6589 (by rw [map_pow]; exact lt_of_le_of_lt hr h_step_43846), map_pow]
    have hg : v (4 * (X ^ 3 + A * X + B)) ≤ v X ^ 3 :=
      aux_le_lem_1174 4 h4.le (aux_le_lem_2911 aux_sym_6589 (aux_le_lem_2911 aux_sym_6589 (by rw [map_pow])
        (aux_le_lem_1174 A hA h_step_31342)) (hB.trans h_step_14479))
    rw [hφ]
    exact max_eq_right (hg.trans aux_sym_4030.le)

end Bounds

section AuxStruct209

variable {L : Type} [Field L]

private lemma eq_of_weierstrass_lem_35 (W : WeierstrassCurve L) (δ : L) (hδ : δ ≠ 0) (x : L) :
    11664 * aux_sym_6085 W x = δ ^ 6 * (((36 * x + 3 * W.b₂) / δ ^ 2) ^ 3 +
      (-27 * W.c₄ / δ ^ 4) * ((36 * x + 3 * W.b₂) / δ ^ 2) + (-54 * W.c₆ / δ ^ 6)) := by
  simp only [aux_sym_6085, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  field_simp
  ring

open Classical in
private lemma ne_zero_of_weierstrass_lem (W : WeierstrassCurve L) (P : W.toAffine.Point) (hP : P ≠ 0)
    (h2 : P + P ≠ 0) :
    (P + P).xRep 0 * aux_sym_6085 W (P.xRep 0) =
      P.xRep 0 ^ 4 - W.b₄ * P.xRep 0 ^ 2 - 2 * W.b₆ * P.xRep 0 - W.b₈ ∧
      aux_sym_6085 W (P.xRep 0) ≠ 0 := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    by_cases hy : y = W.toAffine.negY x y
    · exact absurd (Affine.Point.add_self_of_Y_eq hy) h2
    rw [Affine.Point.add_self_of_Y_ne hy]
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
    have heq : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
      (Affine.equation_iff x y).1 h.1
    have hd : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
      intro h0
      apply hy
      simp only [Affine.negY]
      linear_combination h0
    have hψ : aux_sym_6085 W x = (2 * y + W.a₁ * x + W.a₃) ^ 2 := by
      simp only [aux_sym_6085, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
      linear_combination (-4 : L) * heq
    refine ⟨?_, by rw [hψ]; exact pow_ne_zero 2 hd⟩
    set ℓ := W.toAffine.slope x x y y with h_step_46911
    have hℓ : ℓ * (2 * y + W.a₁ * x + W.a₃) = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
      have hd' : y - W.toAffine.negY x y = 2 * y + W.a₁ * x + W.a₃ := by
        simp only [Affine.negY]
        ring
      rw [h_step_46911, Affine.slope_of_Y_ne rfl hy, hd', div_mul_cancel₀ _ hd]
    simp only [Affine.addX, aux_sym_6085, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    linear_combination (ℓ * (2 * y + W.a₁ * x + W.a₃) + (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ -
      W.a₁ * y) + W.a₁ * (2 * y + W.a₁ * x + W.a₃)) * hℓ +
      (-4 * (ℓ ^ 2 + W.a₁ * ℓ - W.a₂ - x - x) - (W.a₁ ^ 2 + 4 * W.a₂ + 8 * x)) * heq

private lemma of_weierstrass_lem_47 (W : WeierstrassCurve L) (x : L) :
    46656 * (36 * (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) + 3 * W.b₂ * aux_sym_6085 W x) =
      (36 * x + 3 * W.b₂) ^ 4 + 54 * W.c₄ * (36 * x + 3 * W.b₂) ^ 2 +
        432 * W.c₆ * (36 * x + 3 * W.b₂) + 729 * W.c₄ ^ 2 := by
  simp only [aux_sym_6085, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  linear_combination (-419904 : L) * W.b_relation

open Classical in
private lemma ne_zero_of_weierstrass_lem_7 (W : WeierstrassCurve L) (δ : L) (hδ : δ ≠ 0)
    (h_step_17614 : (11664 : L) ≠ 0) (P : W.toAffine.Point) (hP : P ≠ 0) (h2 : P + P ≠ 0) :
    4 * (weierstrassDef_48 W δ P ^ 3 + (-27 * W.c₄ / δ ^ 4) * weierstrassDef_48 W δ P +
        (-54 * W.c₆ / δ ^ 6)) * weierstrassDef_48 W δ (P + P) =
      weierstrassDef_48 W δ P ^ 4 - 2 * (-27 * W.c₄ / δ ^ 4) * weierstrassDef_48 W δ P ^ 2 -
        8 * (-54 * W.c₆ / δ ^ 6) * weierstrassDef_48 W δ P + (-27 * W.c₄ / δ ^ 4) ^ 2 ∧
    weierstrassDef_48 W δ P ^ 3 + (-27 * W.c₄ / δ ^ 4) * weierstrassDef_48 W δ P +
      (-54 * W.c₆ / δ ^ 6) ≠ 0 := by
  obtain ⟨h1, hψ⟩ := ne_zero_of_weierstrass_lem W P hP h2
  have hs := eq_of_weierstrass_lem_35 W δ hδ (P.xRep 0)
  simp only [weierstrassDef_48]
  have hg : ((36 * P.xRep 0 + 3 * W.b₂) / δ ^ 2) ^ 3 +
      (-27 * W.c₄ / δ ^ 4) * ((36 * P.xRep 0 + 3 * W.b₂) / δ ^ 2) + (-54 * W.c₆ / δ ^ 6) =
      11664 * aux_sym_6085 W (P.xRep 0) / δ ^ 6 := by
    rw [hs]
    field_simp
  rw [hg]
  refine ⟨?_, div_ne_zero (mul_ne_zero h_step_17614 hψ) (pow_ne_zero 6 hδ)⟩
  calc _ = 46656 * (36 * ((P + P).xRep 0 * aux_sym_6085 W (P.xRep 0)) +
        3 * W.b₂ * aux_sym_6085 W (P.xRep 0)) / δ ^ 8 := by
        field_simp
        ring
    _ = ((36 * P.xRep 0 + 3 * W.b₂) ^ 4 + 54 * W.c₄ * (36 * P.xRep 0 + 3 * W.b₂) ^ 2 +
        432 * W.c₆ * (36 * P.xRep 0 + 3 * W.b₂) + 729 * W.c₄ ^ 2) / δ ^ 8 := by
        rw [h1, of_weierstrass_lem_47]
    _ = _ := by
        field_simp
        ring

end AuxStruct209

private lemma finset_prod_eq_of_prime_lem_2 {G : Type} [AddCommGroup G] (f : G → ℝ) {p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) {T : G} (hT : addOrderOf T = p) :
    ∏ k ∈ Finset.Ico 1 p, f (k • T + k • T) = ∏ k ∈ Finset.Ico 1 p, f (k • T) := by
  have hrw : ∀ k : ℕ, k • T + k • T = ((2 * k) % p) • T := fun k => by
    rw [← two_nsmul, smul_smul, ← hT, mod_addOrderOf_nsmul]
  simp_rw [hrw]
  have hmem : ∀ k ∈ Finset.Ico 1 p, (2 * k) % p ∈ Finset.Ico 1 p := by
    intro k hk
    rw [Finset.mem_Ico] at hk ⊢
    refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.mod_lt _ hp.pos⟩
    rcases (Nat.Prime.dvd_mul hp).1 (Nat.dvd_of_mod_eq_zero h0) with h | h
    · exact absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
    · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hinj : Set.InjOn (fun k => (2 * k) % p) (Finset.Ico 1 p : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
    have hcop : Nat.gcd p 2 = 1 :=
      Nat.Coprime.gcd_eq_one ((Nat.coprime_primes hp Nat.prime_two).2 (by omega))
    have h := Nat.ModEq.cancel_left_of_coprime hcop (show 2 * a ≡ 2 * b [MOD p] from hab)
    rw [Nat.ModEq, Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at h
    exact h
  have himage : (Finset.Ico 1 p).image (fun k => (2 * k) % p) = Finset.Ico 1 p := by
    apply Finset.eq_of_subset_of_card_le
    · intro m hm
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hm
      exact hmem k hk
    · rw [Finset.card_image_of_injOn hinj]
  rw [← Finset.prod_image (f := fun m => f (m • T)) hinj, himage]

theorem aux_lem_5535 : weierstrassPrimeFinsetDef_2 := by
  classical
  intro L _ v W δ p T aux_sym_6589 hΔ hp aux_sym_8215 hvp hj hδ hT
  have aux_sym_6035 : δ ≠ 0 := by
    rintro rfl
    exact hΔ (by rw [← hδ]; ring)
  have hcop : ∀ q : ℕ, q.Prime → q < p → Nat.Coprime q p := fun q hq hqp =>
    (Nat.coprime_primes hq hp).2 (by omega)
  have h2 : v (2 : L) = 1 := by
    exact_mod_cast aux_eq_lem_152 aux_sym_6589 hvp (hcop 2 Nat.prime_two (by omega))
  have h3 : v (3 : L) = 1 := by
    exact_mod_cast aux_eq_lem_152 aux_sym_6589 hvp (hcop 3 Nat.prime_three (by omega))
  have hunit : ∀ a b : ℕ, v ((2 : L) ^ a * 3 ^ b) = 1 := fun a b => by
    rw [map_mul, map_pow, map_pow, h2, h3, one_pow, one_pow, one_mul]
  have h4 : v (4 : L) = 1 := by
    rw [show (4 : L) = 2 ^ 2 * 3 ^ 0 by norm_num]; exact hunit 2 0
  have h_step_19903 : v (27 : L) = 1 := by
    rw [show (27 : L) = 2 ^ 0 * 3 ^ 3 by norm_num]; exact hunit 0 3
  have h_step_37546 : v (54 : L) = 1 := by
    rw [show (54 : L) = 2 ^ 1 * 3 ^ 3 by norm_num]; exact hunit 1 3
  have h_step_17614 : v (11664 : L) = 1 := by
    rw [show (11664 : L) = 2 ^ 4 * 3 ^ 6 by norm_num]; exact hunit 4 6
  have h_step_34892 : v (136048896 : L) = 1 := by
    rw [show (136048896 : L) = 2 ^ 8 * 3 ^ 12 by norm_num]; exact hunit 8 12
  have h_step_32545 : 0 < v δ := v.pos aux_sym_6035
  have h_step_38616 : v W.Δ = v δ ^ 12 := by rw [← hδ, map_pow]
  have h_step_8279 : v W.c₄ ≤ v δ ^ 4 := by
    have h' : v W.c₄ ^ 3 ≤ (v δ ^ 4) ^ 3 := by rw [← pow_mul, ← h_step_38616]; exact hj
    exact (pow_le_pow_iff_left₀ (v.nonneg _) (by positivity) (by norm_num)).1 h'
  have h_step_46974 : v W.c₆ ≤ v δ ^ 6 := by
    have hrel : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination W.c_relation
    have h1728 : v (1728 : L) ≤ 1 := by
      exact_mod_cast aux_sym_6589.apply_natCast_le_one (n := 1728) (by simp) (by simp)
    have h' : v W.c₆ ^ 2 ≤ (v δ ^ 6) ^ 2 := by
      rw [← map_pow, hrel, ← pow_mul]
      refine aux_le_lem_9140 aux_sym_6589 ?_ (aux_le_lem_1174 _ h1728 h_step_38616.le)
      rw [map_pow, show 6 * 2 = 4 * 3 by norm_num, pow_mul]
      exact pow_le_pow_left₀ (v.nonneg _) h_step_8279 3
    exact (pow_le_pow_iff_left₀ (v.nonneg _) (by positivity) (by norm_num)).1 h'
  obtain ⟨A, h_step_53407⟩ : ∃ A : L, A = -27 * W.c₄ / δ ^ 4 := ⟨_, rfl⟩
  obtain ⟨B, h_step_18648⟩ : ∃ B : L, B = -54 * W.c₆ / δ ^ 6 := ⟨_, rfl⟩
  have hA : v A ≤ 1 := by
    rw [h_step_53407, map_div₀, map_mul, map_neg_eq_map, h_step_19903, one_mul, map_pow,
      div_le_one (pow_pos h_step_32545 4)]
    exact h_step_8279
  have hB : v B ≤ 1 := by
    rw [h_step_18648, map_div₀, map_mul, map_neg_eq_map, h_step_37546, one_mul, map_pow,
      div_le_one (pow_pos h_step_32545 6)]
    exact h_step_46974
  have hD : v (4 * A ^ 3 + 27 * B ^ 2) = 1 := by
    have he : 4 * A ^ 3 + 27 * B ^ 2 = -136048896 := by
      rw [h_step_53407, h_step_18648]
      field_simp
      linear_combination 78732 * W.c_relation + 136048896 * hδ
    rw [he, map_neg_eq_map, h_step_34892]
  have aux_sym_8036 : ∀ m ∈ Finset.Ico 1 p, m • T ≠ 0 := by
    intro m hm h0
    rw [Finset.mem_Ico] at hm
    have := Nat.le_of_dvd (by omega) (hT ▸ addOrderOf_dvd_of_nsmul_eq_zero h0)
    omega
  have hrw : ∀ k : ℕ, k • T + k • T = ((2 * k) % p) • T := fun k => by
    rw [← two_nsmul, smul_smul, ← hT, mod_addOrderOf_nsmul]
  have hne2 : ∀ k ∈ Finset.Ico 1 p, k • T + k • T ≠ 0 := by
    intro k hk
    rw [hrw]
    apply aux_sym_8036
    rw [Finset.mem_Ico] at hk ⊢
    refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.mod_lt _ hp.pos⟩
    rcases (Nat.Prime.dvd_mul hp).1 (Nat.dvd_of_mod_eq_zero h0) with h | h
    · exact absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
    · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have h_step_30301 : (11664 : L) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h_step_17614
    exact zero_ne_one h_step_17614
  have hψ : ∀ P : W.toAffine.Point, v (aux_sym_6085 W (P.xRep 0)) =
      v δ ^ 6 * v (weierstrassDef_48 W δ P ^ 3 + A * weierstrassDef_48 W δ P + B) := by
    intro P
    have hs := congrArg v (eq_of_weierstrass_lem_35 W δ aux_sym_6035 (P.xRep 0))
    rw [map_mul, h_step_17614, one_mul, map_mul, map_pow] at hs
    rw [hs, h_step_53407, h_step_18648]
    rfl
  have h_step_2030 : ∀ P : W.toAffine.Point, P ≠ 0 → P + P ≠ 0 →
      v (weierstrassDef_48 W δ P ^ 3 + A * weierstrassDef_48 W δ P + B) *
          max 1 (v (weierstrassDef_48 W δ (P + P))) = max 1 (v (weierstrassDef_48 W δ P)) ^ 4 := by
    intro P hP hP2
    obtain ⟨hd, hg0⟩ := ne_zero_of_weierstrass_lem_7 W δ aux_sym_6035 h_step_30301 P hP hP2
    rw [← h_step_53407, ← h_step_18648] at hd hg0
    have hm := aux_lem_1914 aux_sym_6589 hA hB h4 hD (X := weierstrassDef_48 W δ P)
    rw [← hd, map_mul, map_mul, map_mul, h4, one_mul] at hm
    have h_step_9735 : 0 < v (weierstrassDef_48 W δ P ^ 3 + A * weierstrassDef_48 W δ P + B) := v.pos hg0
    rw [← hm, mul_max_of_nonneg _ _ h_step_9735.le, mul_one]
  set M : ℕ → ℝ := fun k => max 1 (v (weierstrassDef_48 W δ (k • T))) with h_step_20107
  set g : ℕ → ℝ := fun k =>
    v (weierstrassDef_48 W δ (k • T) ^ 3 + A * weierstrassDef_48 W δ (k • T) + B) with h_step_45057
  have aux_sym_8200 : (∏ k ∈ Finset.Ico 1 p, g k) * ∏ k ∈ Finset.Ico 1 p, M k =
      (∏ k ∈ Finset.Ico 1 p, M k) ^ 4 := by
    have h_step_3546 := finset_prod_eq_of_prime_lem_2 (fun P => max 1 (v (weierstrassDef_48 W δ P))) hp
      (by omega) hT
    calc (∏ k ∈ Finset.Ico 1 p, g k) * ∏ k ∈ Finset.Ico 1 p, M k =
        (∏ k ∈ Finset.Ico 1 p, g k) *
          ∏ k ∈ Finset.Ico 1 p, max 1 (v (weierstrassDef_48 W δ (k • T + k • T))) :=
          congrArg _ h_step_3546.symm
      _ = ∏ k ∈ Finset.Ico 1 p, M k ^ 4 := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun k hk => h_step_2030 _ (aux_sym_8036 k hk) (hne2 k hk)
      _ = _ := Finset.prod_pow _ _ _
  have h_step_52482 : 0 < ∏ k ∈ Finset.Ico 1 p, M k :=
    Finset.prod_pos fun k _ => lt_of_lt_of_le one_pos (le_max_left _ _)
  have hg3 : ∏ k ∈ Finset.Ico 1 p, g k = (∏ k ∈ Finset.Ico 1 p, M k) ^ 3 := by
    apply mul_right_cancel₀ h_step_52482.ne'
    rw [aux_sym_8200]
    ring
  have h_step_28292 : v (weierstrassFinsetProdDef W p T) = (∏ k ∈ Finset.Ico 1 p, g k) ^ 2 := by
    rw [weierstrassFinsetProdDef, map_div₀, map_pow, map_pow, map_prod, h_step_38616]
    rw [Finset.prod_congr rfl fun k _ => hψ (k • T), Finset.prod_mul_distrib,
      Finset.prod_const, Nat.card_Ico]
    have aux_sym_5406 : ((v δ ^ 6) ^ (p - 1)) ^ 2 = (v δ ^ 12) ^ (p - 1) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]
      ring_nf
    rw [mul_pow, aux_sym_5406, mul_div_cancel_left₀ _ (pow_ne_zero _ (pow_ne_zero _ h_step_32545.ne'))]
  rw [h_step_28292, hg3, ← pow_mul, Finset.prod_pow]

end AuxNs3019
