import Proofs.NumberField.NumberFieldMvpolyMatrix119
import Proofs.MvPolynomial.MvpolyMatrixDetLe44
import Proofs.Derivation.DerivationMvpolyMatrixLe7
set_option autoImplicit false
noncomputable section
namespace AuxNs893.AuxNs643
open Matrix Complex aux_sym_9078 aux_sym_2832
open MvPolynomial (aeval)
open aux_sym_3620 (aux_sym_6058 aux_sym_8248 Le)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 ht aux_sym_3795 aux_decl_452 aux_decl_328)
open aux_sym_2832.aux_sym_7288.aux_sym_2880
open AuxNs893.H (aux_sym_6415)
variable {g r M N : ℕ} {k : AuxStruct297} {X α : Type} [Fintype X] [Fintype α] {D : AuxStruct232 g r M k X α}

theorem complex_aeval_eq_of_mvpoly_lem {C : Type} (ζ : k) (u p q : C → k) (P : MvPolynomial (Option (Fin 4 × C)) ℚ) :
    ((aeval (aux_sym_5827 ζ u p q) P : k) : ℂ) = aeval (aux_sym_5827 (ζ : ℂ) (fun c => u c) (fun c => p c) fun c => q c) P :=
  (aeval_eq_of_ring_hom_lem (algebraMap k ℂ) _ P).trans (congrArg (aeval · P) (aux_eq_lem_12172 (algebraMap k ℂ) (map_inv₀ _) ζ u p q))
theorem le_of_number_field_lem_123 [NumberField k] : aux_sym_9766 (2⁻¹ : k) ≤ 1 := by
  have := Height.logHeight₁_add_le (1 : k) 1
  rw [one_add_one_eq_two, Height.logHeight₁_one, NumberField.totalWeight_eq_finrank] at this
  rw [aux_sym_9766, Height.logHeight₁_inv]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  nlinarith [Real.log_le_sub_one_of_pos two_pos, Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]
namespace AuxStruct232.AuxNs149
variable (h : D.AuxNs149 N)
include h
theorem aux_ne_zero_lem_901 (c : aux_sym_2711 M D.T) (o : aux_sym_6554 r) : aux_sym_3795 M (aux_sym_358 D.T) (c.1 o) (aux_sym_2814 D.T o) ≠ 0 :=
  left_ne_zero_of_mul (aux_sym_2649 h.mem.1 o (c.1 o) ▸ c.2 o)
theorem aux_decl_281 (c : aux_sym_2711 M D.T) (o : aux_sym_6554 r) (b : aux_sym_6119 g M) :
    (D.x (c, .inl (o, b)) : ℂ) = aux_sym_3795 M (aux_sym_358 D.T) b (aux_sym_2814 D.T o) / aux_sym_3795 M (aux_sym_358 D.T) (c.1 o) (aux_sym_2814 D.T o) :=
  (h.x c _).trans (by rw [aux_sym_10007, Sum.elim_inl, aux_sym_2649 h.mem.1, aux_sym_2649 h.mem.1, mul_div_mul_right _ _ (AuxNs6879.aux_ne_zero_lem_866 _)])
theorem aux_ne_zero_lem_863 (c : aux_sym_2711 M D.T) (χ : X) : D.x (c, .inr χ) ≠ 0 := fun e =>
  Finset.prod_ne_zero_iff.2 (fun o _ => zpow_ne_zero _ (c.2 o)) ((h.x c (.inr χ)).symm.trans (congrArg Subtype.val e))
theorem complex_eq_lem_636 {v : D.aux_sym_7350 → k} {Δ} (t : D.aux_sym_6854 v Δ) (o : aux_sym_6554 r) (b : aux_sym_6119 g M) :
    (D.aux_sym_1797 v (o, b) : ℂ) = aux_decl_452 M (aux_sym_358 D.T) (D.c₀.1 none) 0 (aux_sym_2814 Δ o) b := by
  rw [h.A o]
  exact (map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun c _ =>
    (map_mul _ _ _).trans (congrArg (_ * ·) ((t.2.2 D.c₀).1 (o, c))))
theorem aux_sym_378 {c : aux_sym_2711 M D.T} {o : aux_sym_6554 r} {A : aux_sym_6119 g M → k} {b : aux_sym_6119 g M} (e : ∀ w, aux_decl_452 M (aux_sym_358 D.T) (D.c₀.1 none) 0 w b =
    ∑ a, A a * aux_decl_452 M (aux_sym_358 D.T) (c.1 o) (aux_sym_2814 D.T o) w a) {v : D.aux_sym_7350 → k} (t : ∃ Δ, D.aux_sym_6854 v Δ) :
    D.aux_sym_1797 v (o, b) = ∑ a, A a * v (c, .inl (o, a)) := t.elim fun _ t => Subtype.ext ((h.complex_eq_lem_636 t o b).trans ((e _).trans
  ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun a _ =>
    (map_mul _ _ _).trans (congrArg (_ * ·) ((t.2.2 c).1 (o, a))))).symm))
theorem aux_sym_7167 (c : aux_sym_2711 M D.T) (o : aux_sym_6554 r) (a : aux_sym_6119 g M) : ∃ J : aux_sym_6119 g M → k, ∀ v : D.aux_sym_7350 → k, (∃ Δ, D.aux_sym_6854 v Δ) →
    v (c, .inl (o, a)) = ∑ b, J b * D.aux_sym_1797 v (o, b) :=
  ⟨fun b => aeval (aux_sym_5827 D.ζ D.u 0 fun e => D.x (c, .inl (o, e))) (D.𝒟 (c.1 o) a b), fun v ⟨Δ, t⟩ => Subtype.ext
    (((t.2.2 c).1 (o, a)).trans (((h.aux_sym_7230 _ _ (aux_sym_2814 Δ o) (h.aux_ne_zero_lem_901 c o)).1 a).trans ((map_sum (algebraMap k ℂ) _ _).trans
      (Finset.sum_congr rfl fun b _ => (map_mul _ _ _).trans (congrArg₂ (· * ·) ((complex_aeval_eq_of_mvpoly_lem ..).trans (by
        simp only [h.ζ, h.u, h.aux_decl_281]; rfl)) (h.complex_eq_lem_636 t o b)))).symm))⟩
theorem sum_eq_lem_662 (c : aux_sym_2711 M D.T) (χ : X) : ∃ J : aux_sym_3063 g r M → k, ∀ v : D.aux_sym_7350 → k, (∃ Δ, D.aux_sym_6854 v Δ) →
    D.aux_sym_5926 v (c, χ) - D.aux_sym_5926 v (D.c₀, χ) = ∑ p, J p * D.aux_sym_1797 v p := by
  choose J aux_sym_5952 using fun o => h.aux_sym_7167 D.c₀ o (c.1 o)
  refine ⟨fun p => D.e χ p.1 * ((D.x (D.c₀, .inl (p.1, c.1 p.1)))⁻¹ * J p.1 p.2), fun v t => ?_⟩
  simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, ← aux_sym_5952 _ v t]
  obtain ⟨Δ, t⟩ := t
  refine Subtype.ext ?_
  push_cast
  rw [(t.2.2 c).2, (t.2.2 D.c₀).2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  have := eq_of_complex_lem_15 h.mem.2 (aux_sym_2814 D.T o) (aux_sym_2814 Δ o) (s := 0) (by rw [zero_smul, add_zero]; exact h.aux_ne_zero_lem_901 D.c₀ o)
    (by rw [zero_smul, add_zero]; exact h.aux_ne_zero_lem_901 c o)
  rw [zero_smul, add_zero] at this
  rw [← mul_sub, aux_sym_2217, aux_sym_2217, add_sub_add_right_eq_sub, h.aux_decl_281, (t.2.2 D.c₀).1]
  exact congrArg _ this.symm
theorem aux_eq_zero_lem_1002 {δ : D.aux_sym_7350 → k} (z : D.aux_sym_1797 δ = 0) : D.aux_decl_181 δ 0 D.c₀ = 0 := funext fun χ => by
  refine sub_eq_zero.2 (Finset.sum_eq_zero fun o _ => mul_eq_zero_of_right _ (Subtype.ext ((complex_aeval_eq_of_mvpoly_lem ..).trans ?_))).symm
  have := (h.aux_sym_7230 _ _ 0 (h.aux_ne_zero_lem_901 D.c₀ o)).2
  rw [show aux_decl_452 M (aux_sym_358 D.T) (D.c₀.1 none) 0 0 = 0 from funext fun c => by simp [aux_decl_452]] at this
  simp only [h.ζ, h.u, h.aux_decl_281, z]
  exact this.symm.trans (by simp [aux_decl_328])
theorem aux_sym_9131 (v : AbsoluteValue k ℝ) : ∃ c, D.auxDef_10927 v c := by
  have : Nonempty (aux_sym_6119 g M) := ⟨D.c₀.1 none⟩
  choose c hc using fun o => Finite.exists_max fun b => v (D.x (D.c₀, .inl (o, b)))
  have ne : ∀ o, aux_sym_2832.co M D.T (o, c o) ≠ 0 := fun o e => by
    have a : D.x (D.c₀, .inl (o, c o)) = 0 := Subtype.ext ((h.x _ _).trans (div_eq_zero_iff.2 (.inl e)))
    have b : D.x (D.c₀, .inl (o, D.c₀.1 o)) = 1 := Subtype.ext ((h.x _ _).trans (div_self (D.c₀.2 o)))
    have := hc o (D.c₀.1 o)
    rw [a, b, map_one, map_zero] at this
    exact not_lt.2 this one_pos
  refine ⟨⟨c, ne⟩, fun p => ?_⟩
  have : D.x (⟨c, ne⟩, .inl p) = D.x (D.c₀, .inl p) / D.x (D.c₀, .inl (p.1, c p.1)) := Subtype.ext ((h.x _ _).trans
    ((map_div₀ (algebraMap k ℂ) _ _).trans ((congrArg₂ (· / ·) (h.x _ _) (h.x _ _)).trans
      (div_div_div_cancel_right₀ (D.c₀.2 p.1) _ _))).symm)
  rw [this, map_div₀]
  exact div_le_one_of_le₀ (hc p.1 p.2) (v.nonneg _)
theorem card_option_le_lem_5 : Fintype.card (D.aux_sym_7350 ⊕ D.Φ) ≤ N ∧ Fintype.card (aux_sym_3063 g r M) ≤ N ∧ Fintype.card X ≤ N ∧
    Fintype.card (aux_sym_6554 r × Option (Fin 4 × aux_sym_6119 g M)) ≤ N ∧ Fintype.card (aux_sym_6554 r) ≤ N ∧ Fintype.card (aux_sym_6119 g M) ≤ N := by
  have a := h.card
  have b : Fintype.card D.Φ ≤ Fintype.card D.aux_sym_7350 := Fintype.card_le_of_injective (Prod.map id Sum.inr : D.Φ → D.aux_sym_7350)
    (Function.injective_id.prodMap Sum.inr_injective)
  have c : _ ≤ Fintype.card D.aux_sym_7350 := Fintype.card_le_of_injective (Prod.mk D.c₀ : _ → D.aux_sym_7350) (Prod.mk_right_injective _)
  have d := Fintype.card_le_of_injective (fun p : aux_sym_6554 r × Option (Fin 4 × aux_sym_6119 g M) =>
    (.inr (.inl (p.1, false, p.2)) : α ⊕ AuxNs4034 g r M X)) fun p q e => by simpa [Prod.ext_iff] using e
  have e : _ ≤ Fintype.card (aux_sym_3063 g r M) := Fintype.card_le_of_injective (fun o : aux_sym_6554 r => (o, D.c₀.1 none))
    (Prod.mk_left_injective _)
  have f : _ ≤ Fintype.card (aux_sym_3063 g r M) := Fintype.card_le_of_injective (Prod.mk none) (Prod.mk_right_injective _)
  rw [Fintype.card_sum] at c ⊢
  omega
end AuxStruct232.AuxNs149

def aux_sym_7833 {ν : Type} {ρ : ℕ} (v : AbsoluteValue k ℝ) (ι : D.aux_sym_7350 → ν) (x : ν → k) (aux_sym_6360 : ν → Bool) (d : Fin ρ → ν → k)
    (c : aux_sym_2711 M D.T) (w : Fin ρ → k) (b : ℝ) : Prop := 1 ≤ b ∧ ((∃ p, w = fun i => D.aux_sym_1797 (d i ∘ ι) p) ∨
  (∃ χ, w = fun i => D.aux_sym_5926 (d i ∘ ι) (c, χ)) ∨ ∃ j, aux_sym_6360 j = false ∧ (w = fun i => d i j) ∧ max 1 (v (x j)) ^ 2 ≤ b)
theorem use [NumberField k] (h : D.AuxNs149 N) {γ ν : Type} [Fintype γ] [Fintype ν] {κ : γ → k}
    (hκ : Set.range D.auxDef_206 ⊆ Set.range κ) {W : Submodule k (ν → k)} {x : ν → k} {Y : ℝ} (fr : aux_sym_1965 W x D.aux_sym_8494 Y)
    (hY : ht κ + 1 ≤ Y) (hν : Fintype.card ν ≤ N) (ι : D.aux_sym_7350 → ν) (hx : ∀ j, x (ι j) = D.x j) (aux_sym_6360 : ν → Bool)
    (l1 : ∀ j, aux_sym_6360 (ι j) = j.2.isRight) {ρ a n : ℕ} (a0 : 0 < a) (a3 : a ≤ 3) (hn : n ≤ aux_sym_8248 5 N) {d : Fin ρ → ν → k}
    (hρ : ρ = Module.finrank k W) (hd : ∀ i, d i ∈ W ∧ ∃ Δ, D.aux_sym_6854 (d i ∘ ι) Δ) {y y' : k} (aux_sym_3129 : y' ≠ 0)
    (H : ∀ (v : AbsoluteValue k ℝ) c (E P : ℝ), D.auxDef_10927 v c → AuxNs4682 v E → v 2⁻¹ ≤ E → (∀ z ∈ Set.range κ, v z ≤ E) →
      (∀ (w : Fin ρ → Fin ρ → k) (b : Fin ρ → ℝ), (∀ j, aux_sym_7833 v ι x aux_sym_6360 d c (w j) (b j)) → v (of w).det ≤ P * ∏ j, b j) →
        v y ≤ E ^ n * P ^ a ∧ v y' ≤ E ^ n * P ^ a) : aux_sym_9766 (y / y') ≤ aux_sym_8248 8 N * Y := by
  classical
  have : Nonempty (aux_sym_6119 g M) := ⟨D.c₀.1 none⟩
  have h_step_41282 : ρ ≤ N := hρ.trans_le (W.finrank_le.trans ((Module.finrank_fintype_fun_eq_card k).trans_le hν))
  refine (fr (Option γ) ρ a (n + (Fintype.card (Fin ρ → aux_sym_6119 g M) + N * ρ) * a) d aux_sym_6360 (fun o => o.elim 2⁻¹ κ) y y' a0 hρ
    (fun i => (hd i).1) aux_sym_3129 fun v => ?_).trans ?_
  · obtain ⟨c, hb⟩ := h.aux_sym_9131 v
    refine ⟨{j | aux_sym_6360 j = true → ∃ χ, j = ι (c, .inr χ)}, fun j hj e => ?_, fun E R hE ht hR hM => ?_⟩
    · obtain ⟨χ, rfl⟩ := hj e
      rw [hx]
      exact ⟨h.aux_ne_zero_lem_863 c χ, fun O => h.tor v c χ O hb⟩
    have t2 : ∀ z ∈ Set.range κ, v z ≤ E := by rintro _ ⟨z, rfl⟩; exact ht (some z)
    have aux_sym_5432 : 1 ≤ E ^ N := one_le_pow₀ hE.1
    have aux_sym_1545 : ∀ j, aux_sym_6360 j = false → (aux_sym_6360 j = true → ∃ χ, j = ι (c, .inr χ)) ∧ (aux_sym_7274 aux_sym_6360 x d j = fun i => d i j) ∧
        aux_sym_9956 v aux_sym_6360 x j = max 1 (v (x j)) ^ 2 := fun j e =>
      ⟨fun z => absurd (e.symm.trans z) Bool.false_ne_true, funext fun i => by simp [aux_sym_7274, e], by simp [aux_sym_9956, e]⟩
    have := H v c E (E ^ (Fintype.card (Fin ρ → aux_sym_6119 g M) + N * ρ) * R) hb hE (ht none) t2 fun w b hr => by
      have aux_sym_8407 : ∀ j, b j ≤ E ^ N * b j := fun j => le_mul_of_one_le_left (zero_le_one.trans (hr j).1) aux_sym_5432
      have aux_sym_3389 : ∀ j, 0 ≤ E ^ N * b j := fun j => (zero_le_one.trans (hr j).1).trans (aux_sym_8407 j)
      refine (matrix_det_le_lem_4 (C := aux_sym_6119 g M) hE hR (fun j => (aux_sym_1698 _ _ _ _).le) hM aux_sym_3389 fun j => ?_).trans (le_of_eq ?_)
      · obtain ⟨a1, ⟨⟨o, e⟩, a2⟩ | ⟨χ, a2⟩ | ⟨f, a0, a2, a3⟩⟩ := hr j
        · obtain ⟨A, a3, aux_sym_6438⟩ := h.om v E c o hE (ht none)
            (fun e => ⟨t2 _ (hκ ⟨.inr (some (0, e)), rfl⟩), t2 _ (hκ ⟨.inr (some (1, e)), rfl⟩)⟩) hb
          refine ⟨A e, fun c' => ι (c, .inl (o, c')), a2.trans (funext fun i => (h.aux_sym_378 (aux_sym_6438 · e) (hd i).2).trans ?_),
            fun c' => ⟨(aux_sym_1545 _ (l1 _)).1, mul_le_mul (a3 e c') (le_trans ?_ a1) (aux_sym_1698 _ _ _ _).le (zero_le_one.trans aux_sym_5432)⟩⟩
          · rw [Finset.sum_apply]
            exact Finset.sum_congr rfl fun c' _ => congrArg (A e c' * ·) (congrFun (aux_sym_1545 _ (l1 _)).2.1 i).symm
          · exact ((aux_sym_1545 _ (l1 (c, .inl (o, c')))).2.2.trans (by rw [hx, max_eq_left (hb _), one_pow])).le
        · exact aux_sym_5458.one' (aux_sym_3389 j) ⟨ι (c, .inr χ), fun _ => ⟨χ, rfl⟩, a2.trans (funext fun i => by simp [aux_sym_7274, l1, hx, AuxStruct232.aux_sym_5926]),
            le_trans (by simp [aux_sym_9956, l1]) (a1.trans (aux_sym_8407 j))⟩
        · exact aux_sym_5458.one' (aux_sym_3389 j) ⟨f, (aux_sym_1545 f a0).1, a2.trans (aux_sym_1545 f a0).2.1.symm, (aux_sym_1545 f a0).2.2.trans_le (a3.trans (aux_sym_8407 j))⟩
      · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        ring
    rwa [mul_pow, ← mul_assoc, ← pow_mul, ← pow_add] at this
  have aux_sym_5270 : 0 ≤ ht κ := (aux_sym_7288.aux_sym_2880.aux_sym_8026 κ).symm ▸ Finset.sum_nonneg fun _ _ => aux_le_lem_3373 _
  have b : a + 2 * (n + (Fintype.card (Fin ρ → aux_sym_6119 g M) + N * ρ) * a) ≤ aux_sym_8248 8 N :=
    ((Le.aux_lem_283 (by omega)).add (Le.mul Le.aux_sym_373 (Le.add (fun _ => hn) ((((Le.aux_decl_256 h_step_41282).card_lem_99.card_lem_54 (Le.aux_decl_256 h.card_option_le_lem_5.2.2.2.2.2)).add
      ((Le.aux_decl_256 le_rfl).mul (Le.aux_decl_256 h_step_41282))).mul (Le.aux_lem_283 (by omega))))) : Le 8 N _) h.aux_sym_7269
  generalize n + (Fintype.card (Fin ρ → aux_sym_6119 g M) + N * ρ) * a = m at b
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by linarith))
  rw [aux_sym_7288.aux_sym_2880.aux_sym_8026, Fintype.sum_option, Nat.cast_add, add_mul, Nat.cast_mul, mul_comm _ (m : ℝ), mul_assoc]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)) _
  have := le_of_number_field_lem_123 (k := k)
  change aux_sym_9766 (2⁻¹ : k) + ∑ i, aux_sym_9766 (κ i) + 1 ≤ _
  rw [← aux_sym_7288.aux_sym_2880.aux_sym_8026, Nat.cast_ofNat]
  linarith
theorem aux_sym_2116 [NumberField k] (hN : aux_sym_6058 N) {β : Type} [Fintype β] (c : Fintype.card β ≤ N) {Y : ℝ} (aux_sym_3415 : 0 ≤ Y) {y : β → k}
    (h : ∀ i, aux_sym_9766 (y i) ≤ aux_sym_8248 8 N * Y) : ht y ≤ aux_sym_8248 9 N * Y := by
  rw [aux_sym_7288.aux_sym_2880.aux_sym_8026]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans ?_
  rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (((Le.aux_decl_256 c).mul (fun _ => le_rfl) : Le 9 N _) hN)) aux_sym_3415

theorem aux_sym_5353 : auxDef_4493 := by
  classical
  intro g r M k _ X α γ _ _ _ D N κ h hκ W Y ρ d φ hρ hd ⟨J, aux_sym_5952⟩ h_step_54887 hc fr hY
  obtain ⟨c1, -, aux_sym_10146, aux_sym_10046, aux_sym_4544, -⟩ := h.card_option_le_lem_5
  have aux_sym_5270 : 0 ≤ ht κ := (aux_sym_7288.aux_sym_2880.aux_sym_8026 κ).symm ▸ Finset.sum_nonneg fun _ _ => aux_le_lem_3373 _
  refine aux_sym_2116 h.aux_sym_7269 aux_sym_10146 (by linarith) fun χ => ?_
  rw [← div_one (D.aux_decl_181 _ _ _ χ)]
  refine use h hκ fr hY c1 .inl (fun _ => rfl) (Sum.elim (fun j => j.2.isRight) fun _ => false) (fun _ => rfl)
    (a := 3) (n := aux_sym_8248 4 N + 1) (by norm_num) le_rfl ((Le.add (fun _ => le_rfl) Le.aux_sym_373 : Le 5 N _) h.aux_sym_7269)
    (d := fun i => Sum.elim (d i) (φ i)) hρ hd one_ne_zero fun v c E R hb hE h2 ht H => ?_
  have h1 : ∀ j, aux_sym_7833 v .inl (Sum.elim D.x (D.aux_sym_5926 (d 0))) (Sum.elim (fun j => j.2.isRight) fun _ => false)
      (fun i => Sum.elim (d i) (φ i)) c (fun i => if j = i then 1 else 0) 1 := fun j =>
    ⟨le_rfl, .inl ⟨J j, funext fun i => (congrFun (congrFun aux_sym_5952 j) i).symm⟩⟩
  have a1 := aux_lem_23837 v H h1 0 (h1 0)
  have a2 := aux_lem_23837 v H h1 0 ⟨le_rfl, .inr (.inl ⟨χ, rfl⟩)⟩
  have a3 := aux_lem_23837 v H h1 0 ⟨one_le_pow₀ (le_max_left _ _), .inr (.inr ⟨.inr (c, χ), rfl, rfl, le_rfl⟩)⟩
  have s : aux_sym_6415 (aux_sym_8248 1 N) (-∑ o, D.e χ o * MvPolynomial.rename (Prod.mk o) (D.W (c.1 o))) :=
    (AuxNs893.H.aux_sym_6415.aux_sym_39 fun o _ => (AuxNs893.H.aux_sym_6415.int ((h.e χ).2 o)).mul ((h.sq _).1.aux_sym_9758 _)).aux_sym_191.mono (le_trans (by
      rw [Finset.card_univ]; omega) ((Le.mul (a := 3) Le.aux_sym_373 (Le.aux_decl_256 le_rfl) : Le 1 N _) h.aux_sym_7269))
  have aux_sym_6438 := AuxNs893.H.aux_sym_3189 _ k v E _ (fun p : aux_sym_6554 r × _ => aux_sym_5827 D.ζ D.u (fun b => D.aux_sym_1797 (d 0) (p.1, b))
    (fun b => D.x (c, .inl (p.1, b))) p.2) _ (h.aux_sym_7269.aux_sym_8248 1) (aux_sym_10046.trans (aux_sym_3620.aux_le_lem_8309 1 N)) s hE h2 fun p =>
      aux_lem_22924 (fun z => v z ≤ E) (ht _ (hκ ⟨.inr none, rfl⟩))
        (fun e => ⟨ht _ (hκ ⟨.inr (some (0, e)), rfl⟩), ht _ (hκ ⟨.inr (some (1, e)), rfl⟩)⟩)
        (fun e => ht _ (h_step_54887 ⟨_, rfl⟩)) (fun e => (hb _).trans hE.1) p.2
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_lem_22738 hE.1 ((map_one v).ge.trans ((congrArg v (if_pos rfl)).ge.trans a1)) a2 a3 aux_sym_6438
    (aux_sym_3620.aux_eq_lem_8616 3 1 N).le
  refine ⟨?_, (map_one v).le.trans aux_sym_5404⟩
  rw [← hc c, pow_succ', mul_assoc, AuxStruct232.aux_decl_181, sub_eq_add_neg]
  refine hE.add aux_sym_8407 (le_trans (le_of_eq (congrArg v ?_)) aux_sym_6691)
  simp only [map_neg, map_sum, map_mul, map_intCast, MvPolynomial.aeval_rename]
  rfl

theorem aux_sym_10406 : aux_sym_10207 := by
  classical
  intro g r M k _ X α γ _ _ _ D N κ h hκ W Y aux_sym_5737 aux_sym_5630 fr hY
  obtain ⟨c1, c2, -⟩ := h.card_option_le_lem_5
  rw [Fintype.card_sum] at c1
  have aux_sym_5270 : 0 ≤ ht κ := (aux_sym_7288.aux_sym_2880.aux_sym_8026 κ).symm ▸ Finset.sum_nonneg fun _ _ => aux_le_lem_3373 _
  have aux_sym_3415 : 0 ≤ Y := by linarith
  obtain ⟨ρ, hρ⟩ := Nat.exists_eq_succ_of_ne_zero (_root_.mt Submodule.finrank_eq_zero.1 aux_sym_5737)
  let B := Module.finBasisOfFinrankEq k W hρ
  obtain ⟨Ω, h_step_54887⟩ : ∃ Ω : aux_sym_3063 g r M → Fin (ρ + 1) → k, ∀ p, Ω p = fun i => D.aux_sym_1797 (B i) p := ⟨_, fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : aux_sym_2711 M D.T → X → Fin (ρ + 1) → k, ∀ c χ, L c χ = fun i => D.aux_sym_5926 (B i) (c, χ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨aux_sym_3044, m, inj, hcb⟩ : ∃ aux_sym_3044 : (Fin (ρ + 1) → k) → D.aux_sym_7350 → k, (∀ x, aux_sym_3044 x ∈ W) ∧ (∀ x, aux_sym_3044 x = 0 → x = 0) ∧
      ∀ x j, aux_sym_3044 x j = ∑ i, (B i).1 j * x i := ⟨fun x => (∑ i, x i • B i).1, fun x => Subtype.property _, fun x e =>
    funext (Fintype.linearIndependent_iff.1 B.linearIndependent x (Subtype.ext e)), fun x j => by simp [mul_comm]⟩
  have aux_sym_9003 : ∀ x p, D.aux_sym_1797 (aux_sym_3044 x) p = Ω p ⬝ᵥ x := fun x p => by
    simp only [AuxStruct232.aux_sym_1797, hcb, dotProduct, h_step_54887, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have aux_sym_6212 : ∀ x c χ, D.aux_sym_5926 (aux_sym_3044 x) (c, χ) = L c χ ⬝ᵥ x := fun x c χ => by
    simp only [AuxStruct232.aux_sym_5926, hcb, dotProduct, hL, Finset.mul_sum, mul_assoc]
  have aux_sym_2337 : ∀ δ ∈ W, D.aux_sym_1797 δ = 0 → ∀ c χ, D.aux_sym_5926 δ (c, χ) = D.aux_sym_5926 δ (D.c₀, χ) := fun δ a z c χ =>
    (h.sum_eq_lem_662 c χ).elim fun J e => sub_eq_zero.1 ((e δ (aux_sym_5630 δ a)).trans (by simp [z]))
  have rk : (of (Sum.elim Ω (L D.c₀))).rank = ρ + 1 := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x hx => inj x (funext ?_)),
      Module.finrank_fin_fun]
    have z : D.aux_sym_1797 (aux_sym_3044 x) = 0 := funext fun p => (aux_sym_9003 x p).trans (congrFun hx (.inl p))
    rintro ⟨c, ⟨o, a⟩ | χ⟩
    · exact (h.aux_sym_7167 c o a).elim fun J e => (e _ (aux_sym_5630 _ (m x))).trans (by simp [z])
    · exact (mul_eq_zero.1 ((aux_sym_2337 _ (m x) z c χ).trans ((aux_sym_6212 x _ χ).trans (congrFun hx (.inr χ))))).resolve_left
        (inv_ne_zero (h.aux_ne_zero_lem_863 c χ))
  have key : ∀ I : Fin (ρ + 1) → aux_sym_3063 g r M ⊕ X, (∀ j : Fin (ρ + 1), (j : ℕ) < (of Ω).rank → (I j).isLeft = true) →
      (of fun j => Sum.elim Ω (L D.c₀) (I j)).det ≠ 0 → ∀ c,
      (of fun j => Sum.elim Ω (L c) (I j)).det = (of fun j => Sum.elim Ω (L D.c₀) (I j)).det := fun I hI aux_sym_8036 c => by
    refine matrix_det_eq_of_finrank_lem ((rank_le_card_width (of Ω)).trans (Fintype.card_fin _).le) (Submodule.span _ (Set.range Ω))
      (rank_eq_finrank_span_row (of Ω)).symm _ _ (fun j hj => ?_) (fun j => ?_) aux_sym_8036
    · obtain ⟨p, e⟩ := Sum.isLeft_iff.1 (hI j hj)
      rw [e]
      exact ⟨Submodule.subset_span ⟨p, rfl⟩, rfl⟩
    · rcases I j with p | χ
      · exact (sub_self (Ω p)).symm ▸ zero_mem _
      · obtain ⟨J, e⟩ := h.sum_eq_lem_662 c χ
        have : L c χ - L D.c₀ χ = ∑ p, J p • Ω p := funext fun i => by
          simp only [hL, h_step_54887, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e _ (aux_sym_5630 _ (B i).2)]
        exact this.symm ▸ sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have z0 : aux_sym_9766 (0 : k) ≤ aux_sym_8248 8 N * Y := le_trans (by simp [aux_sym_9766]) (mul_nonneg (Nat.cast_nonneg _) aux_sym_3415)
  obtain ⟨x, x0, x1, aux_sym_9368⟩ | ⟨Z, J, aux_sym_2778, y2⟩ := aux_sym_10074.aux_sym_5818 k {z | aux_sym_9766 z ≤ aux_sym_8248 8 N * Y} (ρ + 1) _ _ _ Ω (L D.c₀) rfl rk ρ.succ_pos
    fun I I' hI => by
      by_cases n1 : (of fun j => Sum.elim Ω (L D.c₀) (I j)).det = 0
      · rw [n1, zero_div]; exact z0
      by_cases aux_sym_6544 : (of fun j => Sum.elim Ω (L D.c₀) (I' j)).det = 0
      · rw [aux_sym_6544, div_zero]; exact z0
      refine use h hκ fr hY ((Nat.le_add_right _ _).trans c1) id (fun _ => rfl) (fun j => j.2.isRight) (fun _ => rfl)
        (a := 1) (n := 0) one_pos (by norm_num) (Nat.zero_le _) (d := fun i => B i) hρ.symm
        (fun i => ⟨(B i).2, aux_sym_5630 _ (B i).2⟩) aux_sym_6544 fun v c E P _ _ _ _ H => ?_
      have fin : ∀ I : Fin (ρ + 1) → aux_sym_3063 g r M ⊕ X, v (of fun j => Sum.elim Ω (L c) (I j)).det ≤ E ^ 0 * P ^ 1 := fun I => by
        refine (H _ (fun _ => 1) fun j => ⟨le_rfl, ?_⟩).trans (by simp)
        rcases I j with p | χ
        · exact .inl ⟨p, h_step_54887 p⟩
        · exact .inr (.inl ⟨χ, hL c χ⟩)
      rw [← key I (fun j => (hI j).1.2) n1 c, ← key I' (fun j => (hI j).2.2) aux_sym_6544 c]
      exact ⟨fin I, fin I'⟩
  · have z : D.aux_sym_1797 (aux_sym_3044 x) = 0 := funext fun p => (aux_sym_9003 x p).trans (x1 p)
    exact .inl ⟨aux_sym_3044 x, m x, fun e => x0 (inj x e), z, h.aux_eq_zero_lem_1002 z, aux_sym_2116 h.aux_sym_7269 ((Nat.le_add_left _ _).trans c1) aux_sym_3415
      fun ⟨c, χ⟩ => by rw [aux_sym_2337 _ (m x) z, aux_sym_6212]; exact aux_sym_9368 χ⟩
  · exact .inr ⟨ρ, fun i => aux_sym_3044 fun j => Z j i, hρ.symm, fun i => m _, ⟨J, Matrix.ext fun j i =>
      (aux_sym_9003 _ _).trans (congrFun (congrFun aux_sym_2778 j) i)⟩, aux_sym_2116 h.aux_sym_7269 c2 aux_sym_3415 fun p => by rw [aux_sym_9003]; exact y2 p 0⟩
end AuxNs893.AuxNs643
