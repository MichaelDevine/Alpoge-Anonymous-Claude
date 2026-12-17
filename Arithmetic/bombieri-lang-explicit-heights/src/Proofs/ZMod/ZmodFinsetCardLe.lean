module

public import Proofs.ZMod.ZmodFinset

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs325

variable {Δ : Type} {q r m k : ℕ} [NeZero q] [NeZero r] [NeZero m] [NeZero k]

theorem aux_le_lem_4354 {X : aux_sym_1797 → ZMod q} {V : aux_sym_1797 → ℤ} (hX : AuxNs2909 X) (hi : Indep X V) {b : ℝ} (hb : ∀ ω, |(V ω : ℝ)| ≤ b) :
    aux_sym_297 (fun ω => (((X ω + V ω).val : ℕ) : ℤ) ≠ (X ω).val + V ω) ≤ b / q := by
  simpa only [ZMod.card] using le_of_finset_card_lem_19 hX hi (fun v x => (((x + v).val : ℕ) : ℤ) ≠ x.val + v) fun ω => by
    convert (card_lem_12 q (V ω)).trans (hb ω)

theorem finset_of_zmod_lem_9 {X : aux_sym_1797 → ZMod q} {Z : aux_sym_1797 → Δ} (hX : AuxNs2909 X) (hi : Indep X Z) (c : ℤ) (P : Δ → ℤ → Prop) :
    aux_sym_297 (fun ω => P (Z ω) ((X ω).val + c)) = 𝔼 a ∈ Finset.Ico c (c + q), aux_sym_297 fun ω => P (Z ω) a :=
  (aux_eq_lem_14091 hX hi fun z x => P z (x.val + c)).trans (zmod_finset_eq_lem_7 q c fun a => aux_sym_297 fun ω => P (Z ω) a)

theorem finset_mem_of_zmod_lem_2 {E : aux_sym_1797 → ZMod m} {K : aux_sym_1797 → ZMod k} {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 (aux_sym_352 E K)) (hi : Indep (aux_sym_352 E K) Z)
    (c : ℤ) (P : Δ → ℤ → Prop) : aux_sym_297 (fun ω => P (Z ω) ((E ω).val + m * (K ω).val + c)) =
      𝔼 a ∈ Finset.Ico c (c + m * k), aux_sym_297 fun ω => P (Z ω) a :=
  (aux_eq_lem_14091 hE hi fun z x => P z (x.1.val + m * x.2.val + c)).trans
    (zmod_finset_lem_2 m k c fun a => aux_sym_297 fun ω => P (Z ω) a)

theorem aux_lem_16472 (hk : q / m = k) {X : aux_sym_1797 → ZMod q} {Z : aux_sym_1797 → Δ} (hX : AuxNs2909 X) (hi : Indep X Z) :
    ∃ (E : aux_sym_1797 → ZMod m) (K : aux_sym_1797 → ZMod k), AuxNs2909 (aux_sym_352 E K) ∧ Indep (aux_sym_352 E K) Z ∧
      aux_sym_297 (fun ω => ((X ω).val : ℤ) ≠ (E ω).val + m * (K ω).val) ≤ m / q := by
  obtain ⟨W, hW, h_step_34015⟩ := aux_lem_9289 (ZMod m × ZMod k) hi.2.1
  have hle : m * k ≤ q := hk ▸ Nat.mul_div_le q m
  have hlt : q < m * k + m := hk ▸ Nat.lt_mul_div_succ q (NeZero.pos m)
  have hpos : 0 < m * k := Nat.mul_pos (NeZero.pos m) (NeZero.pos k)
  obtain ⟨g, hg, hτ⟩ := aux_le_lem_9096 (V := fun ω => ((X ω).val : ℤ))
    (V' := fun ω => ((W ω).1.val + m * (W ω).2.val : ℤ)) hi.2.1 (hX.1.comp fun x => (x.val : ℤ))
    (hW.1.comp fun x => (x.1.val + m * x.2.val : ℤ)) (τ := m / q) fun A => by
      have h₁ := finset_of_zmod_lem_9 hX hi 0 fun z a => (z, a) ∈ A
      have h₂ := finset_mem_of_zmod_lem_2 (E := fun ω => (W ω).1) (K := fun ω => (W ω).2) hW h_step_34015 0 fun z a => (z, a) ∈ A
      simp only [add_zero, zero_add] at h₁ h₂
      rw [h₁, h₂, ← Nat.cast_mul]
      refine (le_abs_self _).trans ((card_le_of_finset_lem_42 (Finset.Ico_subset_Ico le_rfl (by omega))
        (Finset.nonempty_Ico.2 (by omega)) (fun _ => aux_sym_9130 _) fun _ => aux_sym_607 _).trans ?_)
      simp only [Int.card_Ico, sub_zero, Int.toNat_natCast]
      gcongr
      rw [sub_le_iff_le_add']
      exact_mod_cast hlt.le
  refine ⟨fun ω => (aux_decl_574 g W ω).1, fun ω => (aux_decl_574 g W ω).2, hW.aux_decl_574 g, hg ▸ h_step_34015.aux_decl_574 g, ?_⟩
  exact (aux_eq_lem_4678 fun _ => ne_comm).trans_le hτ

theorem aux_lem_8555 (hm : m ≤ q) {X : aux_sym_1797 → ZMod q} {Z : aux_sym_1797 → Δ} (hX : AuxNs2909 X) (hi : Indep X Z) :
    ∃ E : aux_sym_1797 → ZMod m, AuxNs2909 E ∧ Indep E Z ∧ aux_sym_297 (fun ω => E ω ≠ (X ω).val) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, h_step_53596, hτ⟩ := aux_lem_16472 (m := m) rfl hX hi
  refine ⟨E, (aux_sym_3104.1 hE).1, aux_lem_28188 h_step_53596 fun _ _ e => congrArg Prod.fst e,
    aux_le_lem_3536 hτ fun ω e => ?_⟩
  simpa using (congrArg (Int.cast : ℤ → ZMod m) e).symm

theorem zmod_le_lem_40 {Q : ℕ} [NeZero Q] (hk : q / Q = k) {X : aux_sym_1797 → ZMod q} {Y : aux_sym_1797 → ZMod r}
    (h : AuxNs2909 (aux_sym_352 X Y)) : ∃ (E : aux_sym_1797 → ZMod Q) (Y' : aux_sym_1797 → ZMod r) (K : aux_sym_1797 → ZMod k),
      AuxNs2909 (aux_sym_352 E Y') ∧ AuxNs2909 K ∧ Indep K (aux_sym_352 E Y') ∧
      aux_sym_297 (fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E ω).val + Q * (Y' ω).val) ≤ Q / q + k / r ∧
      aux_sym_297 (fun ω => ((Y' ω).val : ℤ) ≠ (Y ω).val + (K ω).val) ≤ k / r := by
  obtain ⟨hX, hY, hi⟩ := aux_sym_3104.1 h
  obtain ⟨E, K, h_step_8498, h_step_2077, hτ⟩ := aux_lem_16472 hk hX hi
  obtain ⟨hE, hK, h_step_29477⟩ := aux_sym_3104.1 h_step_8498
  obtain ⟨hY', h_step_37643⟩ := h_step_2077.symm.aux_sym_4519 hY fun c => Equiv.addRight ((c.2.val : ℤ) : ZMod r)
  have hw := aux_le_lem_4354 (V := fun ω => ((K ω).val : ℤ)) (b := k) hY
    (aux_lem_22720 h_step_2077.symm fun _ _ e => congrArg (fun c : ZMod Q × ZMod k => (c.2.val : ℤ)) e) fun ω => by
      rw [Int.cast_natCast, Nat.abs_cast]
      exact_mod_cast (ZMod.val_lt _).le
  refine ⟨E, fun ω => Y ω + (((K ω).val : ℤ) : ZMod r), K,
    aux_sym_3104.2 ⟨hE, hY', (aux_lem_22720 h_step_37643 fun _ _ e => congrArg Prod.fst e).symm⟩, hK,
    aux_lem_22720 (h_step_37643.aux_lem_58 h_step_29477).1.symm fun _ _ e => congrArg Prod.swap e,
    (aux_le_lem_2945 fun ω h₁ h₂ => ?_).trans (add_le_add hτ hw), hw⟩
  rw [not_not] at h₁ h₂ ⊢
  rw [h₁, h₂]
  ring

section auxDef_9118
variable {A B Q : ℕ} [NeZero Q] {X : aux_sym_1797 → ZMod (2 * A + 1)} {Y : aux_sym_1797 → ZMod (2 * B + 1)}

open Classical in
theorem finset_le_lem_34 (hk : (2 * A + 1) / Q = k) (h : AuxNs2909 (aux_sym_352 X Y)) {M : ℕ} (h₁ : Q * B ≤ M) (h₂ : M ≤ Q * B + Q)
    (S : Set ℤ) : |aux_sym_297 (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ∈ S) -
      𝔼 a ∈ Finset.Icc (-M : ℤ) M, if a ∈ S then (1 : ℝ) else 0| ≤
      Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ) + (2 * A + 3 * Q + 1) / (M + 1) := by
  obtain ⟨E, Y', -, hE, -, -, hτ, -⟩ := zmod_le_lem_40 hk h
  have aux_sym_3679 := (aux_le_lem_7304 _ _ fun a : ℤ => a + -(A + Q * B) ∈ S).trans hτ
  have law := finset_mem_of_zmod_lem_2 hE (aux_lem_29309 hE.1) (-(A + Q * B)) fun _ a => a ∈ S
  have ind : ∀ a : ℤ, aux_sym_297 (fun _ => a ∈ S) = if a ∈ S then (1 : ℝ) else 0 := fun a => by
    by_cases ha : a ∈ S <;> simp [aux_sym_297, ha]
  simp only [ind] at law
  rw [law, aux_eq_lem_4678 (B := fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ∈ S) fun ω => by ring_nf] at aux_sym_3679
  exact (abs_sub_le _ _ _).trans (add_le_add aux_sym_3679 (finset_le_lem_9 (NeZero.pos Q) h₁ h₂
    (fun a => by positivity) fun a => by split_ifs <;> norm_num))

theorem zmod_le_lem_5 (hk : (2 * A + 1) / Q = k) (hm : m ≤ k) (h : AuxNs2909 (aux_sym_352 X Y)) :
    ∃ E : aux_sym_1797 → ZMod m, AuxNs2909 E ∧ Indep E (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ)) ∧
      aux_sym_297 (fun ω => E ω ≠ (((Y ω).val - B : ℤ) : ZMod m)) ≤
        m / k + k / (2 * B + 1 : ℕ) + 2 * (Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ)) := by
  obtain ⟨E, Y', K, -, hK, hi, hτ, hw⟩ := zmod_le_lem_40 hk h
  obtain ⟨E₂, h_step_26162, hi₂, hτ₂⟩ := aux_lem_8555 hm hK hi
  obtain ⟨h_step_29921, hi₃⟩ := hi₂.aux_sym_4519 h_step_26162 fun c => Equiv.subLeft (((c.2.val - B : ℤ) : ZMod m))
  obtain ⟨E', h_step_42058, hi', hτ'⟩ := aux_le_lem_8576 (V := fun ω => (((Y ω).val - B : ℤ) : ZMod m))
    (h.1.comp fun c => (c.1.val - A + Q * (c.2.val - B) : ℤ)) (h.1.comp fun c => ((c.2.val - B : ℤ) : ZMod m)) h_step_29921
    (aux_lem_22720 hi₃ (Y := fun ω => ((E ω).val - A + Q * ((Y' ω).val - B) : ℤ))
      fun _ _ e => congrArg (fun c : ZMod Q × ZMod (2 * B + 1) => (c.1.val - A + Q * (c.2.val - B) : ℤ)) e)
  refine ⟨E', h_step_42058, hi', hτ'.trans (add_le_add ((aux_le_lem_2945 fun ω h₁ h₂ => ?_).trans (add_le_add hτ₂ hw)) ?_)⟩
  · rw [not_not] at h₁ h₂ ⊢
    simp only [Equiv.subLeft_apply, h₁, h₂]
    push_cast
    ring
  · refine mul_le_mul_of_nonneg_left (aux_le_lem_3536 hτ fun ω e => ?_) zero_le_two
    simp only [Function.comp]
    linarith

theorem aux_le_lem_6932 (h : AuxNs2909 (aux_sym_352 X Y)) (v : ℤ) : ∃ g : auxDef_4947,
    aux_sym_297 (fun ω => aux_decl_574 g (fun ω => (((X ω).val - A : ℤ), ((Y ω).val - B : ℤ))) ω ≠
      (((X ω).val - A + v * ((Y ω).val - B) : ℤ), ((Y ω).val - B : ℤ))) ≤ |(v : ℝ)| * B / (2 * A + 1 : ℕ) := by
  obtain ⟨hX, hY, hi⟩ := aux_sym_3104.1 h
  obtain ⟨g, h_step_40088, h_step_5591⟩ := aux_lem_23983 hX hi fun y => Equiv.addRight ((v * (y.val - B) : ℤ) : ZMod (2 * A + 1))
  have hw := aux_le_lem_4354 (V := fun ω => v * ((Y ω).val - B)) (b := |(v : ℝ)| * B) hX
    (aux_lem_22720 hi fun _ _ e => by simp only [e]) fun ω => by
      have hlt := ZMod.val_lt (Y ω)
      have hb : |((Y ω).val - B : ℤ)| ≤ B := abs_le.2 ⟨by omega, by omega⟩
      rw [Int.cast_mul, abs_mul]
      gcongr
      exact_mod_cast hb
  refine ⟨g, aux_le_lem_3536 hw fun ω e => ?_⟩
  have aux_sym_4936 : X (g.1.symm ω) = X ω + (v * ((Y ω).val - B) : ℤ) := congrFun h_step_40088 ω
  have aux_sym_7699 : Y (g.1.symm ω) = Y ω := congrFun h_step_5591 ω
  simp only [Function.comp, aux_sym_4936, aux_sym_7699, e]
  ring_nf
end auxDef_9118

end aux_sym_4249.aux_sym_1256.AuxNs325
