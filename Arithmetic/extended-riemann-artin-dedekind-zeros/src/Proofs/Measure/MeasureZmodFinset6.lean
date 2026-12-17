module
public import Proofs.ZMod.ZmodFinset3

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_1256

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

def zmodDef_264 (s : ℕ) {N N₁ : ℕ} (x : aux_sym_8728 D N) (r : aux_sym_8728 D (N₁ / s)) : aux_sym_8728 D N₁ :=
  fun j => (((x j).val % s + s * (r j).val : ℕ) : ZMod N₁)

def zmodDef_254 (s : ℕ) {N N₁ : ℕ} (x : aux_sym_8728 D N) (r : aux_sym_8728 D (N₁ / s)) : aux_sym_8728 D (N / s) :=
  fun j => (((x j).val / s : ℕ) : ZMod (N / s)) - (((r j).val : ℕ) : ZMod (N / s))

private theorem aux_lt_lem_146 {s N₁ : ℕ} [NeZero N₁] (hs₁ : s ∣ N₁) : 0 < s :=
  Nat.pos_of_ne_zero fun h => NeZero.ne N₁ (Nat.eq_zero_of_zero_dvd (h ▸ hs₁))

private theorem aux_ne_zero_lem_857 {s N₁ : ℕ} [NeZero N₁] (hs₁ : s ∣ N₁) : N₁ / s ≠ 0 :=
  (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N₁)) hs₁) (aux_lt_lem_146 hs₁)).ne'

private theorem aux_eq_lem_14798 {s N N₁ : ℕ} [NeZero N₁] (hs₁ : s ∣ N₁) (x : aux_sym_8728 D N) (r : aux_sym_8728 D (N₁ / s))
    (j : D) : (zmodDef_264 s x r j).val = (x j).val % s + s * (r j).val := by
  haveI : NeZero (N₁ / s) := ⟨aux_ne_zero_lem_857 hs₁⟩
  have hs0 : 0 < s := aux_lt_lem_146 hs₁
  have hr : (r j).val + 1 ≤ N₁ / s := (r j).val_lt
  have h1 : s * (r j).val + s ≤ N₁ := by
    calc s * (r j).val + s = s * ((r j).val + 1) := by ring
      _ ≤ s * (N₁ / s) := Nat.mul_le_mul_left _ hr
      _ = N₁ := Nat.mul_div_cancel' hs₁
  have h2 := Nat.mod_lt (x j).val hs0
  exact ZMod.val_natCast_of_lt (by linarith)

private theorem aux_eq_lem_1120 {s N N₁ : ℕ} [NeZero N] (hs : s ∣ N) {x : aux_sym_8728 D N} {r : aux_sym_8728 D (N₁ / s)} {j : D}
    (h : (r j).val ≤ (x j).val / s) : (zmodDef_254 s x r j).val = (x j).val / s - (r j).val := by
  have hs0 : 0 < s := aux_lt_lem_146 hs
  have hb : (x j).val / s < N / s :=
    (Nat.div_lt_iff_lt_mul hs0).2 (by rw [Nat.div_mul_cancel hs]; exact (x j).val_lt)
  unfold zmodDef_254
  rw [← Nat.cast_sub h]
  exact ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hb)

private theorem aux_bijective_lem_52 {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)] [NeZero (N₁ / s)]
    (hs : s ∣ N) (hs₁ : s ∣ N₁) :
    Function.Bijective fun p : aux_sym_8728 D N × aux_sym_8728 D (N₁ / s) => (zmodDef_264 s p.1 p.2, zmodDef_254 s p.1 p.2) := by
  have hs0 : 0 < s := aux_lt_lem_146 hs
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨x, r⟩ ⟨x', r'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hr : ∀ j, r j = r' j := by
      intro j
      have e1 := congrArg (fun y => (y j).val) h1
      have em : (x j).val % s = (x' j).val % s := by
        have := congrArg (· % s) e1
        simpa only [aux_eq_lem_14798 hs₁, Nat.add_mul_mod_self_left, Nat.mod_mod] using this
      simp only [aux_eq_lem_14798 hs₁, em] at e1
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hs0 (Nat.add_left_cancel e1))
    have h_step_12771 : r = r' := funext hr
    subst h_step_12771
    have hx : ∀ j, x j = x' j := by
      intro j
      have e1 := congrArg (fun y => (y j).val) h1
      have em : (x j).val % s = (x' j).val % s := by
        have := congrArg (· % s) e1
        simpa only [aux_eq_lem_14798 hs₁, Nat.add_mul_mod_self_left, Nat.mod_mod] using this
      have e2 := congrFun h2 j
      simp only [zmodDef_254, sub_left_inj] at e2
      have hb : ∀ y : aux_sym_8728 D N, (y j).val / s < N / s := fun y =>
        (Nat.div_lt_iff_lt_mul hs0).2 (by rw [Nat.div_mul_cancel hs]; exact (y j).val_lt)
      have aux_sym_7311 := congrArg ZMod.val e2
      rw [ZMod.val_natCast_of_lt (hb x), ZMod.val_natCast_of_lt (hb x')] at aux_sym_7311
      apply ZMod.val_injective
      rw [← Nat.mod_add_div (x j).val s, ← Nat.mod_add_div (x' j).val s, em, aux_sym_7311]
    exact Prod.ext (funext hx) rfl
  · have key : N * (N₁ / s) = N₁ * (N / s) := by
      rw [← Nat.mul_div_assoc _ hs₁, ← Nat.mul_div_assoc _ hs, mul_comm]
    simp only [aux_sym_8728, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    rw [← mul_pow, ← mul_pow, key]

private theorem zmod_le_lem_11 {N : ℕ} [NeZero N] (N₁ : ℕ) :
    aux_sym_10343.aux_sym_297 (fun a : ZMod N => a.val < N₁) ≤ (N₁ : ℝ) / N := by
  unfold aux_sym_10343.aux_sym_297
  rw [ZMod.card]
  gcongr
  norm_cast
  calc _ ≤ (Finset.range N₁).card := by
        refine Finset.card_le_card_of_injOn ZMod.val ?_ (ZMod.val_injective N).injOn
        intro a ha
        simpa using ha
    _ = N₁ := Finset.card_range N₁

theorem aux_eq_lem_11566 {s N N₁ : ℕ} [NeZero N] [NeZero N₁] (hs : s ∣ N) (hs₁ : s ∣ N₁)
    (x : aux_sym_8728 D N) (r : aux_sym_8728 D (N₁ / s)) (j : D) :
    (zmodDef_264 s x r j).val % s = (x j).val % s := by
  rw [aux_eq_lem_14798 hs₁]
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

theorem aux_lem_2074 {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)] [NeZero (N₁ / s)]
    (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : aux_sym_1797 → aux_sym_8728 D N} {R₁ : aux_sym_1797 → aux_sym_8728 D (N₁ / s)} (hL : AuxNs2909 L)
    (hR : AuxNs2909 R₁) (h_step_36402 : Indep L R₁) :
    AuxNs2909 (aux_sym_352 (fun ω => zmodDef_264 s (L ω) (R₁ ω)) fun ω => zmodDef_254 s (L ω) (R₁ ω)) := by
  have hp : AuxNs2909 (aux_sym_352 L R₁) := aux_sym_3104.mpr ⟨hL, hR, h_step_36402⟩
  exact aux_sym_1069.aux_lem_17925 hp (Equiv.ofBijective _ (aux_bijective_lem_52 (D := D) hs hs₁))

theorem aux_lem_12009 {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)] [NeZero (N₁ / s)]
    (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : aux_sym_1797 → aux_sym_8728 D N} {R₁ : aux_sym_1797 → aux_sym_8728 D (N₁ / s)} (hL : AuxNs2909 L)
    (hR : AuxNs2909 R₁) (h_step_36402 : Indep L R₁) {Θ : Type} {W : aux_sym_1797 → Θ} (hW : Indep (aux_sym_352 L R₁) W) :
    AuxNs2909 (aux_sym_352 (fun ω => zmodDef_264 s (L ω) (R₁ ω)) fun ω => zmodDef_254 s (L ω) (R₁ ω)) ∧
      Indep (aux_sym_352 (fun ω => zmodDef_264 s (L ω) (R₁ ω)) fun ω => zmodDef_254 s (L ω) (R₁ ω)) W := by
  refine ⟨aux_lem_2074 hs hs₁ hL hR h_step_36402, Indep.mono hW (fun ω ω' h => ?_) (fun _ _ h => h)⟩
  simp only [Prod.mk.injEq] at h
  show (zmodDef_264 s (L ω) (R₁ ω), zmodDef_254 s (L ω) (R₁ ω)) = (zmodDef_264 s (L ω') (R₁ ω'), zmodDef_254 s (L ω') (R₁ ω'))
  rw [h.1, h.2]

theorem card_le_lem_234 (b : Module.Basis D ℤ O) {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)]
    [NeZero (N₁ / s)] (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : aux_sym_1797 → aux_sym_8728 D N} {R₁ : aux_sym_1797 → aux_sym_8728 D (N₁ / s)}
    (hL : AuxNs2909 L) (hR : AuxNs2909 R₁) (h_step_36402 : Indep L R₁) :
    aux_sym_297 (fun ω => aux_sym_1850 b (L ω) ≠ aux_sym_1850 b (zmodDef_264 s (L ω) (R₁ ω)) + (s : O) * aux_sym_1850 b (zmodDef_254 s (L ω) (R₁ ω))) ≤
      Fintype.card D * (N₁ : ℝ) / N := by
  have hsub : ∀ ω, aux_sym_1850 b (L ω) ≠ aux_sym_1850 b (zmodDef_264 s (L ω) (R₁ ω)) + (s : O) * aux_sym_1850 b (zmodDef_254 s (L ω) (R₁ ω)) →
      ∃ j, (L ω j).val < N₁ := by
    intro ω aux_sym_8036
    by_contra hcon
    push_neg at hcon
    refine aux_sym_8036 ?_
    have hle : ∀ c, (R₁ ω c).val ≤ (L ω c).val / s := fun c =>
      ((R₁ ω c).val_lt.le.trans (Nat.div_le_div_right (hcon c)))
    simp only [aux_sym_1850, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [aux_eq_lem_14798 hs₁, aux_eq_lem_1120 hs (hle c)]
    have key : ((L ω c).val : O) = (((L ω c).val % s : ℕ) : O) + (s : O) * (((L ω c).val / s : ℕ) : O) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
    simp only [zsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (hle c), Int.cast_add, Int.cast_mul,
      Int.cast_sub, Int.cast_natCast]
    linear_combination (b c) * key
  refine (AuxNs325.aux_le_lem_3747 hsub).trans ?_
  have hU : aux_sym_1256.aux_sym_297 (fun ω => ∃ j, (L ω j).val < N₁) ≤ ∑ j, aux_sym_1256.aux_sym_297 (fun ω => (L ω j).val < N₁) := by
    unfold aux_sym_1256.aux_sym_297
    have : {ω | ∃ j, (L ω j).val < N₁} = ⋃ j, {ω | (L ω j).val < N₁} := by ext; simp
    rw [this]
    exact MeasureTheory.measureReal_iUnion_fintype_le _
  refine hU.trans ?_
  have hL' : AuxNs2909 (fun ω j => (fun j ω => L ω j) j ω) := hL
  have h_step_40667 : ∀ j, aux_sym_1256.aux_sym_297 (fun ω => (L ω j).val < N₁) ≤ (N₁ : ℝ) / N := by
    intro j
    rw [aux_sym_1069.aux_eq_lem_2616 ((aux_iff_lem_1763.mp hL').1 j) (fun a : ZMod N => a.val < N₁)]
    exact zmod_le_lem_11 N₁
  calc ∑ j, aux_sym_1256.aux_sym_297 (fun ω => (L ω j).val < N₁) ≤ ∑ _j : D, (N₁ : ℝ) / N :=
        Finset.sum_le_sum fun j _ => h_step_40667 j
    _ = Fintype.card D * (N₁ : ℝ) / N := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end aux_sym_9833.Field
