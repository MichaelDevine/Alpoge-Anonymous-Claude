import Proofs.MvPolynomial.MvpolyMatrixFinrankLe4
import Proofs.MvPolynomial.MvpolyPolyMatrixLe29

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.aux_sym_5562
open Matrix aux_sym_6671.L aux_sym_6671.AuxStruct54
open aux_sym_6671.aux_sym_122 (aux_eq_lem_11509)
open aux_sym_2859 (aux_sym_3395)
theorem aux_lem_2824 {n c : ℕ} (H : ∀ (W : aux_sym_5898 n) X, AuxNs200 W X → AuxNs4273 W ((X + 2) ^ c)) : ∀ (V : aux_sym_5898 n) X, AuxNs4273 V X → AuxNs200 V ((X + 2) ^ c) := by
  intro V X h
  have m : ∀ w, w ∈ ⨅ x ∈ V, aux_decl_262 x ↔ ∀ x ∈ V, x ⬝ᵥ w = 0 := fun w => by simp only [Submodule.mem_iInf]; rfl
  have := H _ X ⟨{a | aux_sym_7755 a ∈ V ∧ ∀ i, |a i| ≤ X}, fun _ => And.right, fun w => (m w).trans
    ⟨fun k s q => (dotProduct_comm _ _).trans (k _ q.1), fun k x q => (dotProduct_comm _ _).trans
      (aux_sym_294 (W := aux_decl_262 w) h (fun a p b => k a ⟨p, b⟩) q)⟩⟩
  refine ⟨{a | (aux_sym_7755 a ∈ ⨅ x ∈ V, aux_decl_262 x) ∧ ∀ i, |a i| ≤ ((X + 2) ^ c : ℕ)}, fun _ => And.right,
    fun x => ⟨fun q s k => (m _).1 k.1 x q, fun k => by_contra fun q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (aux_sym_294 (W := aux_decl_262 x) this (fun a p b => k a ⟨p, b⟩)
    ((m _).2 fun y q => (e y).trans (f2.le (Submodule.mem_map_of_mem q)))))
end aux_sym_6671.aux_sym_2902.aux_sym_5562
namespace aux_sym_6671.aux_sym_2639.aux_sym_4937
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_5562
open aux_sym_6671.aux_sym_122 (aux_eq_lem_11509)
attribute [local irreducible] aux_sym_4729.A
set_option maxSynthPendingDepth 3
variable {D : AuxStruct54}
theorem aux_le_lem_8366 {n s : ℕ} {M : aux_sym_5046 n ℝ} (h : ∀ i j, |M i j| ≤ s) (u x : aux_sym_3583 n ℝ) : ‖toBilin' M u x‖ ≤ (n * (n * s) : ℕ) * ‖u‖ * ‖x‖ := by
  have a : ∀ (f g : Fin n → ℝ) (a b : ℝ), (∀ i, |f i| ≤ a) → (∀ i, |g i| ≤ b) → |f ⬝ᵥ g| ≤ n * (a * b) := fun f g a b p q =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * b) fun i _ => (abs_mul _ _).trans_le
      (mul_le_mul (p i) (q i) (abs_nonneg _) ((abs_nonneg _).trans (p i)))).trans_eq (by simp))
  rw [toBilin'_apply', Real.norm_eq_abs]
  exact (a u (M *ᵥ x) ‖u‖ _ (fun i => norm_le_pi_norm u i) fun i => a (M i) x s ‖x‖ (h i) fun j => norm_le_pi_norm x j).trans_eq
    (by push_cast; ring)
open Polynomial in
theorem aux_lem_24215 (ke : aux_sym_4729.AuxNs301.auxDef_3462) {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (sz : aux_sym_4729.AuxNs4961.aux_sym_1601 D aux_sym_6930) (t₀ : aux_sym_3583 D.n ℤ) (ht : ∀ i, |t₀ i| ≤ aux_sym_6930) :
    ∃ c ≤ aux_sym_4729.A 35 aux_sym_6930, ∀ V y (B : ℕ), D.aux_sym_5787 V y → AuxNs4273 V B → ∃ (l : ℤ) (w : aux_sym_3583 D.n ℤ), 0 < l ∧ aux_sym_7755 w ∈ V ∧
    (∀ x ∈ V, ((l : ℚ) • aux_sym_7755 t₀ - aux_sym_7755 w) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x = 0) ∧ ∀ i, |w i| ≤ ((B + 2) ^ c : ℕ) := by
  have hn := sz.1
  obtain ⟨a, _, ha⟩ := aux_sym_4729.AuxNs4961.aux_decl_311 (ke (D.n + 1) (aux_sym_4729.A 1 aux_sym_6930) (aux_sym_4729.AuxNs4961.aux_sym_7269 aux_sym_8675) (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)) (i := 21)
  obtain ⟨b, _, hb⟩ := ke D.n aux_sym_6930 aux_sym_8675 hn
  replace hb := aux_lem_2824 hb
  obtain ⟨K, _, hK⟩ : ∃ K ≤ aux_sym_4729.A 3 aux_sym_6930, ∀ p : Fin D.n × Fin D.n, max (aux_sym_9261 D.L ℤ p.1 p.2).natAbs (t₀ p.1).natAbs ≤ K :=
    (aux_sym_4729.AuxNs301.B.aux_le_lem_7835 aux_sym_8675 sz).elim fun _ k => ⟨_, le_rfl, fun p => max_le ((k.2 p).trans k.1)
      (aux_sym_4729.AuxNs4961.aux_sym_151 (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (ht _))))⟩
  have K1 : ∀ i j, |aux_sym_9261 D.L ℤ i j| ≤ K := fun i j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_left (hK (i, j))))
  have K2 : ∀ i, |t₀ i| ≤ K := fun i => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_right (hK (i, i))))
  obtain ⟨c, H', H⟩ := aux_sym_4729.AuxNs4961.eval_le_lem_25 (((X + 2) ^ b + C D.n * (C K * X) + C D.n * (C K * (C D.n * (C K * X))) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at H H'
  refine ⟨c, H'.trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675), fun V y B h sp => ?_⟩
  obtain ⟨S, s1, s2⟩ := hb V B sp
  obtain ⟨W, m⟩ : ∃ W : aux_sym_5898 (D.n + 1), ∀ p, p ∈ W ↔ p ∘ Fin.succ ∈ V ∧
      ∀ x ∈ V, (p 0 • aux_sym_7755 t₀ - p ∘ Fin.succ) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x = 0 :=
    ⟨V.comap (LinearMap.funLeft ℚ ℚ Fin.succ) ⊓ ⨅ x ∈ V, (aux_decl_262 (aux_sym_9261 D.L ℚ *ᵥ x)).comap
      ((LinearMap.proj 0 : (Fin (D.n + 1) → ℚ) →ₗ[ℚ] ℚ).smulRight (aux_sym_7755 t₀) - LinearMap.funLeft ℚ ℚ Fin.succ), fun p => by
        simp only [Submodule.mem_inf, Submodule.mem_iInf]
        exact and_congr Iff.rfl (forall₂_congr fun x _ => Eq.congr_left (dotProduct_comm (aux_sym_9261 D.L ℚ *ᵥ x) (p 0 • aux_sym_7755 t₀ - p ∘ Fin.succ)))⟩
  have e0 : ∀ (p : aux_sym_3583 (D.n + 1) ℚ) (r : ℤ) (s : aux_sym_3583 D.n ℤ), p ⬝ᵥ aux_sym_7755 (Fin.cons r s) = p 0 * r + (p ∘ Fin.succ) ⬝ᵥ aux_sym_7755 s :=
    fun p r s => Fin.sum_univ_succ _
  have aux_sym_6568 : ∀ {n} (u : aux_sym_3583 n ℤ), aux_sym_7755 (-u) = -aux_sym_7755 u := fun u => funext fun _ => Int.cast_neg _
  have e2 : ∀ (p : aux_sym_3583 (D.n + 1) ℚ) (s : aux_sym_3583 D.n ℤ), p ⬝ᵥ aux_sym_7755 (Fin.cons (t₀ ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ s) (-(aux_sym_9261 D.L ℤ *ᵥ s))) =
      (p 0 • aux_sym_7755 t₀ - p ∘ Fin.succ) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ aux_sym_7755 s := fun p s => by
    have aux_sym_8706 : aux_sym_9261 D.L ℚ *ᵥ aux_sym_7755 s = aux_sym_7755 (aux_sym_9261 D.L ℤ *ᵥ s) := (aux_sym_122.aux_eq_lem_11509 _ _).symm
    have aux_sym_5284 : ∀ u : aux_sym_3583 D.n ℤ, ((t₀ ⬝ᵥ u : ℤ) : ℚ) = aux_sym_7755 t₀ ⬝ᵥ aux_sym_7755 u := fun u => by simp [dotProduct, aux_sym_7755]
    rw [e0, aux_sym_8706, aux_sym_5284, aux_sym_6568, dotProduct_neg, sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_eq_add_neg]
  have aux_sym_2220 := mono (ha W ((B + 2) ^ b + D.n * (K * B) + D.n * (K * (D.n * (K * B)))) ⟨(fun s => Fin.cons 0 s) '' S ∪
    (fun s => Fin.cons (t₀ ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ s) (-(aux_sym_9261 D.L ℤ *ᵥ s))) '' {a | aux_sym_7755 a ∈ V ∧ ∀ i, |a i| ≤ B}, ?_, fun p => ?_⟩) (H B)
  rotate_left
  · rintro _ (⟨s, q, rfl⟩ | ⟨s, q, rfl⟩)
    · exact Fin.cases (abs_zero.trans_le (Int.natCast_nonneg _)) fun i => (s1 s q i).trans (Int.ofNat_le.2 (by omega))
    · have k : ∀ i, |(aux_sym_9261 D.L ℤ *ᵥ s) i| ≤ (D.n * (K * B) : ℕ) := fun i => aux_sym_2926 (K1 i) q.2
      exact Fin.cases ((aux_sym_2926 K2 k).trans (Int.ofNat_le.2 (by omega))) fun i => (abs_neg _).trans_le ((k i).trans (Int.ofNat_le.2 (by omega)))
  · rw [m, s2, Set.forall_mem_union, Set.forall_mem_image, Set.forall_mem_image]
    simp only [e2]
    simp only [e0, Int.cast_zero, mul_zero, zero_add]
    exact and_congr Iff.rfl ⟨fun k s q => k _ q.1, fun k x q =>
      aux_sym_294 (W := (aux_decl_262 (p 0 • aux_sym_7755 t₀ - p ∘ Fin.succ)).comap (aux_sym_9261 D.L ℚ).mulVecLin) sp (fun a u v => k ⟨u, v⟩) q⟩
  obtain ⟨⟨N, aux_sym_3759, d⟩, -⟩ := aux_sym_10256 D V y h
  obtain ⟨u, u1, aux_sym_8753⟩ := d t₀
  obtain ⟨p, p1, p2, aux_sym_838⟩ : ∃ p : aux_sym_3583 (D.n + 1) ℤ, aux_sym_7755 p ∈ W ∧ (∀ i, |p i| ≤ ((B + 2) ^ c : ℕ)) ∧ p 0 ≠ 0 := by
    by_contra! z
    exact (Nat.cast_ne_zero.2 aux_sym_3759.ne' : (N : ℚ) ≠ 0) (aux_sym_294 (W := LinearMap.ker (LinearMap.proj 0 : (Fin (D.n + 1) → ℚ) →ₗ[ℚ] ℚ)) aux_sym_2220
      (fun a u v => Int.cast_eq_zero.2 (z a u v)) ((m (Fin.cons N (aux_sym_7755 u))).2 ⟨u1, aux_sym_8753⟩))
  wlog l : 0 < p 0 generalizing p
  · exact this (-p) (by rw [aux_sym_6568]; exact neg_mem p1) (fun i => (abs_neg _).trans_le (p2 i)) (neg_ne_zero.2 aux_sym_838)
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 l) aux_sym_838))
  exact ⟨p 0, p ∘ Fin.succ, l, ((m _).1 p1).1, ((m _).1 p1).2, fun i => p2 _⟩
end aux_sym_6671.aux_sym_2639.aux_sym_4937
namespace aux_sym_6671.aux_sym_2639.aux_sym_4937
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_5562
attribute [local irreducible] aux_sym_4729.A
set_option maxSynthPendingDepth 3
open Polynomial in
theorem aux_lem_26592 : aux_sym_4729.AuxNs301.auxDef_1770 := fun ke D aux_sym_6930 aux_sym_8675 sz pt => by
  obtain ⟨t₀, ht, h0⟩ := pt
  replace h0 : ∀ x ∈ D.X, ‖x‖ ≤ -aux_decl_12 D (aux_sym_8218 (aux_sym_7755 t₀)) x := h0
  have hn := sz.1
  obtain ⟨c₁, _, pj⟩ := aux_lem_24215 ke aux_sym_8675 sz t₀ ht
  obtain ⟨s₀, _, hs⟩ := aux_sym_4729.AuxNs301.B.aux_le_lem_7835 aux_sym_8675 sz
  obtain ⟨K, _, hA⟩ : ∃ K ≤ aux_sym_4729.A 5 aux_sym_6930, ∀ u x, ‖toBilin' (aux_sym_9261 D.L ℝ) u x‖ ≤ (K : ℝ) * ‖u‖ * ‖x‖ := ⟨D.n * (D.n * s₀), by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675,
    aux_le_lem_8366 fun i j => by
      rw [show aux_sym_9261 D.L ℝ i j = (aux_sym_9261 D.L ℤ i j : ℤ) by simp [aux_sym_9261], ← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hs (i, j)⟩
  have hK := le_refl (K : ℝ)
  obtain ⟨c, H', H⟩ := aux_sym_4729.AuxNs4961.eval_le_lem_25 ((C K * (C D.n * (X * X)) + 1) * (X + 2) ^ c₁ + C D.n * (X * X))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at H H'
  refine ⟨c, H'.trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675), fun V y B κ P h sp aux_sym_2935 ⟨a, a1, a2⟩ => ?_⟩
  replace sp := mono sp (Nat.le_add_right B κ)
  replace aux_sym_2935 := aux_sym_2935.trans (Nat.le_add_left κ B)
  rw [← Nat.cast_add]
  generalize B + κ = Y at sp aux_sym_2935 ⊢
  obtain ⟨l, w, aux_sym_7933, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := pj V y Y h sp
  obtain ⟨m, g, aux_sym_6281, g1, -, g2⟩ := aux_decl_33 (fun a => aux_sym_7755 a ∈ V ∧ ∀ i, |a i| ≤ Y) (aux_sym_294 sp fun a u v => Submodule.subset_span ⟨a, ⟨u, v⟩, rfl⟩)
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z, Z = D.n * (Y * Y) := ⟨_, rfl⟩
  replace H := H Y
  rw [← aux_sym_5944] at H
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (g2 (sub_mem a1 (V.smul_mem ((K * Z + 1 : ℕ) : ℚ) aux_sym_3055)))
  obtain ⟨ν, n1, aux_sym_6544⟩ : ∃ ν : Fin m → ℕ, (∀ l, ν l ≤ Y) ∧
      MvPolynomial.eval (((K * Z + 1 : ℕ) : ℚ) • aux_sym_7755 w + ∑ l, (ν l : ℚ) • aux_sym_7755 (g l)) P ≠ 0 := by
    by_contra! z
    have := aux_eq_zero_lem_1655 _ _ aux_sym_2935 z r
    rw [hr, add_sub_cancel] at this
    exact a2 this
  obtain ⟨s, s1, s2⟩ : ∃ s : aux_sym_3583 D.n ℤ, ∑ l, (ν l : ℚ) • aux_sym_7755 (g l) = aux_sym_7755 s ∧ ∀ i, |s i| ≤ Z :=
    ⟨fun i => ∑ l, (ν l : ℤ) * g l i, funext fun i => by simp [aux_sym_7755, Finset.sum_apply], fun i =>
      (aux_sym_2926 (fun l => (Nat.abs_cast _).trans_le (Int.ofNat_le.2 (n1 l))) fun l => (g1 l).2 i).trans
        (Int.ofNat_le.2 (aux_sym_5944 ▸ Nat.mul_le_mul_right _ aux_sym_6281))⟩
  have aux_sym_7098 : aux_sym_7755 s ∈ V := s1 ▸ sum_mem fun l _ => V.smul_mem _ (g1 l).1
  rw [s1] at aux_sym_6544
  have e : ∀ (k : ℤ) (u : aux_sym_3583 D.n ℤ), aux_sym_7755 (k • u + s) = (k : ℚ) • aux_sym_7755 u + aux_sym_7755 s := fun k u => funext fun i => by simp [aux_sym_7755]
  have pr : ∀ x ∈ D.X, ‖x‖ ≤ -aux_decl_12 D (aux_sym_8218 (aux_sym_7755 (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s))) x := fun x hx => by
    have e' : aux_sym_8218 (aux_sym_7755 (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s)) = ((K * Z + 1) * l : ℝ) • aux_sym_8218 (aux_sym_7755 t₀) + aux_sym_8218 (aux_sym_7755 s) :=
      funext fun i => by simp [aux_sym_8218, aux_sym_7755]
    have aux_sym_8407 := hA (aux_sym_8218 (aux_sym_7755 s)) x
    have aux_sym_6691 : ‖aux_sym_8218 (aux_sym_7755 s)‖ ≤ Z := (pi_norm_le_iff_of_nonneg Z.cast_nonneg).2 fun i => by
      rw [Real.norm_eq_abs, aux_sym_8218, aux_sym_7755, Rat.cast_intCast]; exact_mod_cast s2 i
    have aux_sym_5404 := mul_le_mul_of_nonneg_right (mul_le_mul hK aux_sym_6691 (norm_nonneg _) K.cast_nonneg) (norm_nonneg x)
    have aux_sym_9087 := h0 x hx
    have aux_sym_7089 := mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast aux_sym_7933 : (1 : ℝ) ≤ l) aux_sym_9087 (norm_nonneg x) (by positivity))
      (by positivity : (0 : ℝ) ≤ K * Z + 1)
    rw [toBilin'_apply', Real.norm_eq_abs] at aux_sym_8407
    rw [aux_decl_12] at aux_sym_7089
    rw [e', aux_decl_12, add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith [le_abs_self (aux_sym_8218 (aux_sym_7755 s) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x)]
  obtain ⟨x, x1, aux_sym_9368⟩ := aux_lem_31283 (t := ((K * Z + 1 : ℕ) : ℤ) • w + s) pr h
    (by rw [e]; exact add_mem (V.smul_mem _ aux_sym_3055) aux_sym_7098) fun x hx => by
      rw [e, e, add_sub_add_right_eq_sub, Int.cast_mul, mul_smul, ← smul_sub, smul_dotProduct, aux_sym_2416 x hx, smul_zero]
  · refine ⟨_, x, x1, aux_sym_9368, by rwa [e, Int.cast_natCast], fun i => (abs_add_le _ _).trans (le_trans (add_le_add ?_ (s2 i))
      (by exact_mod_cast H : (((K * Z + 1) * (Y + 2) ^ c₁ : ℕ) : ℤ) + Z ≤ _))⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul (K * Z + 1)]
    exact mul_le_mul_of_nonneg_left (aux_sym_9490 i) (Int.natCast_nonneg _)
end aux_sym_6671.aux_sym_2639.aux_sym_4937
