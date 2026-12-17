import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe58

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_2594.I
open Matrix Complex aux_sym_2832.aux_sym_7288
open aux_sym_2859 (aux_sym_165 aux_sym_529 aux_sym_53 aux_sym_1065 aux_sym_4578 auxDef_13887 aux_sym_8482)
variable {ι κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype κ'] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
  {θ : (ι → ℝ) → ℂ}

def wt {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (a : ℂ)
    (N : ℕ) (P : ι → ℝ) : Γ := aux_sym_225 ν (a⁻¹ • aux_decl_224 E θ N P)

theorem aux_decl_367 (tr : aux_sym_10769) (aux_sym_4960 : auxDef_5618) : ∃ e : ℕ, ∀ {E : Matrix ι ι ℤ} {J θ g H c₀}, aux_sym_4578 E J θ → auxDef_13887 g E θ → aux_sym_1148 θ → 0 < H →
    aux_decl_224 E θ (4 * H) 0 c₀ ≠ 0 → ∀ (P Q : ι → ℝ) (n : ℕ), 0 < n → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ]
      (ν : ℂ →*₀ Γ) t, AuxNs5604 ν t → ∀ C w, C = t ^ 2 ^ Fintype.card ι * aux_sym_225 ν ![1, 1 / 2] ^ g * aux_sym_225 ν (aux_sym_638 (aux_decl_224 E θ (4 * H) 0)) →
      w = wt ν E θ (aux_decl_224 E θ (4 * H) 0 c₀) →
      (w (4 * H) (P + Q) * w (4 * H) (P - Q) ≤ C ^ e * (w (4 * H) P * w (4 * H) Q) ^ 2 ∧
        (w (4 * H) P * w (4 * H) Q) ^ 2 ≤ C ^ e * (w (4 * H) (P + Q) * w (4 * H) (P - Q))) ∧
      w (4 * H) P ^ n ^ 2 ≤ C ^ (e * (n ^ 2 + 1)) * w (4 * H) (n • P) ∧ w (4 * H * n) P ≤ C ^ e * w (4 * H) P := by
  obtain ⟨e, h⟩ := tr
  refine ⟨e, fun {E J θ g H c₀} T q nz H0 h0 P Q n n0 Γ _ ν t p C w hC hw => ?_⟩
  have v : ∀ m : Fin 2 → ℤ, (of fun i => ![P i, Q i]) *ᵥ aux_sym_529 m = (m 0 : ℝ) • P + (m 1 : ℝ) • Q := fun m =>
    funext fun i => by simp [mulVec, dotProduct, aux_sym_529, mul_comm]
  have s := aux_sym_4960 ι E J θ g H n 2 (of fun i => ![P i, Q i]) 0 c₀ T q nz H0 n0 h0 Γ ν t p
  obtain ⟨φ, ψ, s1, s2, aux_sym_7098, aux_sym_9858⟩ : ∃ φ ψ, aux_sym_9112 (n • AddMonoidHom.inl (ι → ℤ) (Fin 2 → ℤ)) (2 * H)
      (t ^ 2 ^ Fintype.card ι * aux_sym_225 ν ![1, 1 / 2] ^ g) (aux_sym_225 ν (aux_sym_638 (aux_decl_224 E θ (4 * H) 0))) φ ψ ∧ (∀ a, ψ a ≠ 0) ∧
      (∀ m, ψ (0, m) = w (4 * H) ((m 0 : ℝ) • P + (m 1 : ℝ) • Q)) ∧
      ∀ a, ν ((aux_decl_224 E θ (4 * H) 0 c₀)⁻¹ * aux_sym_1065 E (aux_sym_53 (4 * H * n) a) θ P) = φ (a, ![1, 0]) :=
    ⟨_, _, s.1, s.2, fun m => hw ▸ congrArg (aux_sym_225 ν) (funext fun c => by
      rw [Prod.mk_add_mk, zero_add, add_zero, aux_decl_79, v, zero_mulVec, dotProduct_zero, exp_zero, mul_one,
        div_eq_inv_mul, show aux_sym_53 (4 * H * n) (fun i => ((n * c i : ℕ) : ℤ)) = aux_sym_53 (4 * H) fun i => ((c i : ℕ) : ℤ) from
          funext fun i => by
            have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n0.ne'
            simp only [aux_sym_53]
            push_cast
            rw [mul_comm (n : ℝ), mul_div_mul_right _ _ this]]
      rfl), fun a => by simp only [aux_decl_79, v]; simp [div_eq_inv_mul]⟩
  obtain ⟨t1, t2, aux_sym_9222, -⟩ := h _ _ _ _ _ _ _ _ _ s1 s2
  rw [← hC] at t1 t2 aux_sym_9222
  refine ⟨by simpa [aux_sym_7098, sub_eq_add_neg] using t1 (0, ![1, 0]) (0, ![0, 1]),
    by simpa [aux_sym_7098, Nat.cast_smul_eq_nsmul] using (aux_sym_9222 (0, ![1, 0]) n).1, (congrFun₂ hw _ _).trans_le
      (aux_lem_18451 fun c => (aux_sym_9858 _).trans_le ?_)⟩
  have a := s1.le (fun i => ((c i : ℕ) : ℤ), ![1, 0]) 0
  have b := t2 (0, ![1, 0]) (fun i => ((c i : ℕ) : ℤ), 0) n n0 ⟨_, rfl⟩
  rw [map_zero, add_zero] at a
  rw [Prod.mk_add_mk, zero_add, add_zero, aux_sym_7098] at b
  simpa using a.trans b

theorem aux_ne_zero_lem_634 (T : aux_sym_4578 E J θ) (nz : aux_sym_1148 θ) {N : ℕ} (h : 0 < N) (h2 : 2 ∣ N) (P) : aux_decl_224 E θ N P ≠ 0 := fun e => by
  obtain ⟨K, rfl⟩ := dvd_iff_exists_eq_mul_left.1 h2
  obtain ⟨c, hc⟩ := nz P
  obtain ⟨z, d, -, k⟩ := complex_eq_lem_469 T h (K • fun i => ((c i : ℕ) : ℤ))
  have := k P
  rw [aux_eq_lem_14646 (pos_of_mul_pos_left h zero_le_two), e, Pi.zero_apply, mul_zero, show aux_sym_53 2 _ = aux_sym_8482 c from
    funext fun i => by simp [aux_sym_53, aux_sym_8482]] at this
  exact mul_ne_zero (aux_ne_zero_lem_412 _) hc this

theorem aux_lem_13630 (h1 : AuxNs474) {x : κ → ℂ} (h : aux_sym_9507 x) (h0 : 0 ≤ complexDef_631 x) :
    aux_sym_9507 (aux_sym_638 x) ∧ complexDef_631 (aux_sym_638 x) ≤ Fintype.card κ * complexDef_631 x := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (complex_ne_zero_lem_8 h).1
  have : Nonempty κ := ⟨i⟩
  have s0 : ∏ l with x l ≠ 0, x l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l hl => (Finset.mem_filter.1 hl).2
  obtain ⟨a, b⟩ := (h1.2.1 _ x h).2 (Finset.univ.filter (x · ≠ 0)).card
  obtain ⟨c, d⟩ := (h1.1 _ _ ((∏ l with x l ≠ 0, x l) • aux_sym_638 x) _ 0 fun Γ _ ν t _ => by
    rw [pow_zero, one_mul, aux_lem_21317]
    refine aux_lem_18451 fun p => ?_
    by_cases z : x p.2 = 0
    · simp [aux_sym_638, z]
    have m : p.2 ∈ Finset.univ.filter (x · ≠ 0) := Finset.mem_filter.2 ⟨Finset.mem_univ _, z⟩
    rw [Pi.smul_apply, smul_eq_mul, aux_sym_638, ← Finset.prod_erase_mul _ _ m, mul_assoc, mul_div_cancel₀ _ z, map_mul,
      map_prod, ← Finset.card_erase_add_one m, pow_succ]
    exact mul_le_mul' (Finset.prod_le_pow_card _ _ _ fun l _ => aux_le_lem_4264 ν x l) (aux_le_lem_4264 ν x _)).2 a
    (smul_ne_zero s0 (Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩))
  have := (h1.2.1 _ _ c).1 _ (inv_ne_zero s0)
  rw [inv_smul_smul₀ s0] at this
  rw [b, Nat.cast_zero, add_zero] at d
  exact ⟨this.1, (this.2.trans_le d).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _)) h0)⟩

theorem aux_sym_6074 (h1 : AuxNs474) {x : κ → ℂ} (h : aux_sym_9507 x) : aux_sym_9507 ![(1 : ℂ), 1 / 2] ∧ complexDef_631 ![(1 : ℂ), 1 / 2] ≤ 1 := by
  have : Nonempty κ := (Function.ne_iff.1 (complex_ne_zero_lem_8 h).1).nonempty
  obtain ⟨a, b⟩ := (h1.2.1 _ x h).2 0
  obtain ⟨c, d⟩ := (h1.1 _ _ ((2 : ℂ) • ![(1 : ℂ), 1 / 2]) _ 1 fun Γ _ ν t p => by
    rw [aux_lem_21317, pow_zero, pow_one, mul_one]
    exact aux_lem_18451 (Fin.forall_fin_two.2 ⟨by simpa [one_add_one_eq_two] using p.2 1 1, by simpa using p.1⟩)).2 a
    (smul_ne_zero two_ne_zero (Function.ne_iff.2 ⟨0, one_ne_zero⟩))
  have := (h1.2.1 _ _ c).1 _ (inv_ne_zero two_ne_zero)
  rw [inv_smul_smul₀ two_ne_zero] at this
  exact ⟨this.1, this.2.trans_le (by rwa [b, Nat.cast_zero, zero_mul, zero_add, Nat.cast_one] at d)⟩

theorem aux_decl_115 (h0 : auxDef_6) {x : κ → ℂ} {y : κ' → ℂ} (x0 : x ≠ 0) (aux_sym_3129 : y ≠ 0)
    (h : aux_sym_9507 fun p : κ × κ' => x p.1 * y p.2) : aux_sym_9507 x ∧ aux_sym_9507 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 aux_sym_3129
  have := ((h0.1 _ _).2.1.1 h).2
  exact ⟨(h0.1 _ _).2.1.2 ⟨x0, fun a b => mul_div_mul_right (x a) (x b) hj ▸ this (a, j) (b, j)⟩,
    (h0.1 _ _).2.1.2 ⟨aux_sym_3129, fun a b => mul_div_mul_left (y a) (y b) hi ▸ this (i, a) (i, b)⟩⟩

theorem aux_lem_12326 : auxDef_1139 := by
  rintro h0 h1 tr aux_sym_4960 nz ι _ _ _ ⟨H, rfl⟩ M0
  obtain ⟨e, lc⟩ := aux_decl_367 (ι := ι) tr aux_sym_4960
  refine ⟨e * (Fintype.card ι + Fintype.card (ι → Fin (4 * H)) + (2 ^ Fintype.card ι : ℕ)),
    fun E J θ g T q hg a0 => ?_⟩
  replace nz := nz ι E J θ g T q
  obtain ⟨c₀, s0⟩ := Function.ne_iff.1 (complex_ne_zero_lem_8 a0).1
  replace lc := fun P Q n n0 Γ (_ : LinearOrderedCommGroupWithZero Γ) ν t p =>
    lc T q nz (by omega) s0 P Q n n0 Γ ν t p _ _ rfl rfl
  have : Nonempty (ι → Fin (4 * H)) := ⟨c₀⟩
  have p0 : 0 ≤ complexDef_631 (aux_decl_224 E θ (4 * H) 0) := a0.elim fun t h => ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  obtain ⟨r1, r2⟩ := aux_lem_13630 h1 a0 p0
  obtain ⟨aux_sym_1252, aux_sym_8663⟩ := aux_sym_6074 h1 a0
  obtain ⟨aux_sym_1726, aux_sym_9842⟩ := (h1.2.1 _ _ aux_sym_1252).2 g
  obtain ⟨aux_sym_6830, aux_sym_10713⟩ := h1.2.2 _ _ _ _ aux_sym_1726 r1
  have key : ∀ {α β : Type} [Fintype α] [Fintype β] [Nonempty β] {x : α → ℂ} {y : β → ℂ} {k : ℕ},
      (∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, AuxNs5604 ν t → aux_sym_225 ν x ≤ (t ^ 2 ^ Fintype.card ι *
        aux_sym_225 ν ![1, 1 / 2] ^ g * aux_sym_225 ν (aux_sym_638 (aux_decl_224 E θ (4 * H) 0))) ^ k * aux_sym_225 ν y) → aux_sym_9507 y → x ≠ 0 → aux_sym_9507 x ∧ complexDef_631 x ≤ complexDef_631 y + k *
          (Fintype.card ι + Fintype.card (ι → Fin (4 * H)) + (2 ^ Fintype.card ι : ℕ)) * (complexDef_631 (aux_decl_224 E θ (4 * H) 0) + 1) :=
    fun {α β} _ _ _ x y k h hy x0 => by
      obtain ⟨aux_sym_8407, aux_sym_6691⟩ := (h1.2.1 _ _ aux_sym_6830).2 k
      obtain ⟨aux_sym_5404, aux_sym_9087⟩ := h1.2.2 _ _ _ _ aux_sym_8407 hy
      refine ((h1.1 _ _ x _ (2 ^ Fintype.card ι * k) fun Γ _ ν t p => ?_).2 aux_sym_5404 x0).imp_right fun b => b.trans ?_
      · rw [aux_lem_15299, aux_lem_21317, aux_lem_15299, aux_lem_21317, pow_mul, ← mul_assoc, ← mul_pow, ← mul_assoc]
        exact h Γ ν t p
      · rw [aux_sym_9087, aux_sym_6691, aux_sym_10713, aux_sym_9842, Nat.cast_mul, add_comm _ (complexDef_631 y), add_assoc, mul_comm _ (k : ℝ), ← mul_add, mul_assoc]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ k.cast_nonneg)
        have := (mul_le_of_le_one_right g.cast_nonneg aux_sym_8663).trans (Nat.cast_le.2 hg)
        have := mul_nonneg (add_nonneg (Fintype.card ι).cast_nonneg (2 ^ Fintype.card ι : ℕ).cast_nonneg) p0
        have := (Fintype.card (ι → Fin (4 * H))).cast_nonneg (α := ℝ)
        linarith
  have sc : ∀ {N P}, aux_sym_9507 ((aux_decl_224 E θ (4 * H) 0 c₀)⁻¹ • aux_decl_224 E θ N P) → aux_sym_9507 (aux_decl_224 E θ N P) := fun h =>
    smul_inv_smul₀ s0 (aux_decl_224 E θ _ _) ▸ ((h1.2.1 _ _ h).1 _ s0).1
  have sc' := fun {N P} (h : aux_sym_9507 (aux_decl_224 E θ N P)) => (h1.2.1 _ _ h).1 _ (inv_ne_zero s0)
  have ne := fun {N} h h2 P => smul_ne_zero (inv_ne_zero s0) (aux_ne_zero_lem_634 T nz (N := N) h h2 P)
  have aux_sym_9071 := ne M0 (Dvd.dvd.mul_right (by norm_num) H)
  have aux_sym_4826 : ∀ P Q, (fun p : _ × _ => ((aux_decl_224 E θ (4 * H) 0 c₀)⁻¹ • aux_decl_224 E θ (4 * H) P) p.1 *
      ((aux_decl_224 E θ (4 * H) 0 c₀)⁻¹ • aux_decl_224 E θ (4 * H) Q) p.2) ≠ 0 := fun P Q => (Function.ne_iff.1 (aux_sym_9071 P)).elim fun i hi =>
    (Function.ne_iff.1 (aux_sym_9071 Q)).elim fun j hj => Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩
  have aux_sym_10535 : ∀ {α : Type} {x : α → ℂ} (k : ℕ), x ≠ 0 → x ^ k ≠ 0 := fun k h =>
    Function.ne_iff.2 ((Function.ne_iff.1 h).imp fun i => pow_ne_zero k)
  have pr := fun P Q (a : aux_sym_9507 (aux_decl_224 E θ (4 * H) P)) (b : aux_sym_9507 (aux_decl_224 E θ (4 * H) Q)) => key (fun Γ _ ν t p => by
    rw [aux_lem_15299, aux_lem_21317, aux_lem_15299]
    exact (lc P Q 1 one_pos Γ _ ν t p).1.1) ((h1.2.1 _ _ (h1.2.2 _ _ _ _ (sc' a).1 (sc' b).1).1).2 2).1
      (aux_sym_4826 (P + Q) (P - Q))
  have pm := fun P Q a b => (aux_decl_115 h0 (aux_sym_9071 _) (aux_sym_9071 _) (pr P Q a b).1).imp sc sc
  let G : AddSubgroup (ι → ℝ) :=
    { carrier := {P | aux_sym_9507 (aux_decl_224 E θ (4 * H) P)}
      zero_mem' := a0
      add_mem' := fun a b => (pm _ _ a b).1
      neg_mem' := fun {P} a => zero_sub P ▸ (pm _ _ a0 a).2 }
  refine ⟨{ G with smul_mem' := fun x P a => sc ((h0.1 _ _).2.1.2 ⟨aux_sym_9071 _, fun i j => ?_⟩) }, fun _ => Iff.rfl,
    fun a => ((h1.1 _ _ _ _ 0 (aux_lem_17471 fun c => ?_)).2 a0 (aux_ne_zero_lem_634 T nz M0 (by omega) _)).1, fun P a => ⟨?_, fun Q b => ?_⟩⟩
  · have := G.zsmul_mem a x.num
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Rat.den_mul_eq_num, mul_smul, Nat.cast_smul_eq_nsmul] at this
    refine .of_pow (pow_pos x.den_pos 2) ?_
    rw [div_pow]
    exact ((h0.1 _ _).2.1.1 (key (fun Γ _ ν t p => by
      rw [aux_lem_21317]
      exact (lc (x • P) 0 x.den x.den_pos Γ _ ν t p).2.1) (sc' this).1 (aux_sym_10535 _ (aux_sym_9071 _))).1).2 i j
  · obtain ⟨z, d, aux_sym_7014, k⟩ := complex_eq_lem_469 T M0 ((fun i => ((c i : ℕ) : ℤ)) + (4 * H) • a)
    have r := aux_sym_2859.D.aux_eq_lem_15002 E M0 one_pos (fun i => ((c i : ℕ) : ℤ)) a
    rw [mul_one, aux_lem_32901] at r
    refine ⟨_ * z, 2 * (4 * H), d, by omega, (mul_pow _ _ _).trans (by rw [r, aux_sym_7014, mul_one]), ?_⟩
    rw [mul_assoc, ← k, aux_eq_lem_16499, aux_eq_lem_6825 M0, aux_decl_224, aux_sym_1065, aux_sym_1065, add_comm (aux_sym_529 a)]
    simp [aux_sym_165, aux_eq_lem_14222]
  · rintro _ aux_sym_3759 ⟨n, rfl⟩
    have := key (fun Γ _ ν t p => (lc P 0 n (pos_of_mul_pos_right aux_sym_3759 M0.le) Γ _ ν t p).2.2) (sc' a).1
      (ne aux_sym_3759 (Dvd.dvd.mul_right (by omega) n) P)
    exact ⟨sc this.1, (sc' (sc this.1)).2 ▸ (sc' a).2 ▸ this.2⟩
  · obtain ⟨c1, c2⟩ := pm P Q a b
    obtain ⟨d1, d2⟩ := h1.2.2 _ _ _ _ (sc' a).1 (sc' b).1
    obtain ⟨d3, aux_sym_5663⟩ := h1.2.2 _ _ _ _ (sc' c1).1 (sc' c2).1
    have aux_sym_6133 := ((h1.2.1 _ _ d1).2 2).2
    have aux_sym_7310 := (pr P Q a b).2
    have h_step_52562 := (key (fun Γ _ ν t p => by
      rw [aux_lem_15299, aux_lem_21317, aux_lem_15299]
      exact (lc P Q 1 one_pos Γ _ ν t p).1.2) d3 (aux_sym_10535 2 (aux_sym_4826 P Q))).2
    rw [aux_sym_6133, d2, aux_sym_5663, (sc' a).2, (sc' b).2, (sc' c1).2, (sc' c2).2, Nat.cast_ofNat] at aux_sym_7310 h_step_52562
    exact abs_le.2 ⟨by linarith, by linarith⟩

end aux_sym_2832.aux_sym_2594.I
