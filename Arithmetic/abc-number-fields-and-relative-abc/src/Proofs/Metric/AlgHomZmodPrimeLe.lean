import Proofs.Metric.ZmodPrimeDist21
import Proofs.Measure.MeasureZmodPrime38
import Proofs.ZMod.AlgHomZmodPrime
import Proofs.Measure.MeasureZmodPrime45

section

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n j Q : ℕ} [NeZero Q] {J m e : ℝ}
  {X : aux_sym_1797 → ZMod Q} {a : W.M.F} {y : aux_sym_6687 W j}

private theorem aux_le_lem_1478 (aux_sym_5952 : 0 < J) (hQ : m * J ^ 5 ≤ Q) : m / Q ≤ J⁻¹ ^ 5 := by
  have h_step_17208 : (0 : ℝ) < Q := Nat.cast_pos.2 (NeZero.pos Q)
  rw [div_le_iff₀ h_step_17208, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hQ

private theorem aux_le_lem_10662 (aux_sym_5952 : 16 ≤ J) : J⁻¹ ^ 5 + J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
  have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) aux_sym_5952
  have : J⁻¹ ^ 5 = J⁻¹ ^ 4 * J⁻¹ := pow_succ _ _
  nlinarith [pow_nonneg h0 4]

omit [Fact p.Prime] in
private theorem zmod_le_lem_24 {Δ : Type} {Z : aux_sym_1797 → Δ} (hX : AuxNs2909 X) (hi : Indep X Z) (aux_sym_5952 : 1 ≤ J)
    (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q) :
    ∃ E : aux_sym_1797 → ZMod (p ^ n), AuxNs2909 E ∧ Indep E Z ∧ aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 _ (aux_sym_1850 X) ω) ≤ J⁻¹ ^ 5 := by
  have hpn : (p : ℝ) ^ n * J ^ 5 ≤ Q := (mul_le_mul_of_nonneg_right hm (by positivity)).trans hQ
  have hpQ : p ^ n ≤ Q := by
    have : (p : ℝ) ^ n ≤ Q := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ aux_sym_5952)) hpn
    exact_mod_cast this
  obtain ⟨E, hE, h_step_53596, hpr⟩ := AuxNs325.aux_lem_8555 (m := p ^ n) hpQ hX hi
  refine ⟨E, hE, h_step_53596, le_trans (le_of_eq (AuxNs1721.aux_eq_lem_4678 fun ω => ?_)) (hpr.trans ?_)⟩
  · simp [aux_sym_4713, aux_sym_1850]
  · push_cast
    exact aux_le_lem_1478 (by linarith) hpn

private theorem zmod_le_lem_22 {Γ : Type} {T : aux_sym_1797 → Γ} {S : Γ → ℤ} (hX : AuxNs2909 X) (hT : Indep T X)
    (hS : ∀ ω, |(S (T ω) : ℝ)| ≤ m) (hjn : j ≤ n) (aux_sym_5952 : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q)
    (hy : Eqv y)
    (aux_sym_3679 : ∀ E : aux_sym_1797 → ZMod (p ^ n), AuxNs2909 E → aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 _ (aux_sym_1850 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) :
    ∃ g, AuxNs4561 X id J T S g ∧ ∃ E : aux_sym_1797 → ZMod (p ^ n), AuxNs2909 E ∧ Indep E T ∧ dist a (y.up n E) ≤ e ∧
      dist (g • a) (y fun ω => aux_sym_27 p j (E ω) + ((S (T ω) : ℤ) : ZMod (p ^ j))) ≤ e := by
  have h_step_1663 := hT.symm
  obtain ⟨g, h_step_40088, h_step_3337⟩ := aux_eq_lem_12612 (f := fun ω => ((S (T ω) : ℤ) : ZMod Q)) hX h_step_1663
    (fun ω ω' h => by simp only [h])
  obtain ⟨E₀, h_step_35869, h_step_8944, h_step_24605⟩ := zmod_le_lem_24 hX h_step_1663 (by linarith) hm hQ
  have h_step_39318 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
    have := aux_le_lem_10662 aux_sym_5952
    have : 0 ≤ J⁻¹ ^ 5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  have h_step_43139 : Indep (aux_decl_574 g E₀) T := h_step_3337 ▸ h_step_8944.aux_decl_574 g
  obtain ⟨h_step_20940, h_step_8804⟩ := AuxNs1721.aux_lem_11754 (f := fun ω => ((S (T ω) : ℤ) : ZMod (p ^ n)))
      (h_step_35869.aux_decl_574 g) h_step_43139
    (fun ω ω' h => by simp only [h])
  refine ⟨g, ⟨h_step_3337, ?_⟩, _, h_step_20940, h_step_8804, aux_sym_3679 _ h_step_20940 ?_, ?_⟩
  · rw [AuxNs1721.aux_eq_zero_lem_490 fun ω h => h (congrFun h_step_40088 ω)]
    positivity
  · have hloc : Loc fun ω => E₀ ω ≠ aux_sym_4713 _ (aux_sym_1850 X) ω :=
      AuxNs325.aux_sym_9630 h_step_35869.1 (hX.1.aux_decl_1006 fun ω ω' h => by simp [aux_sym_4713, aux_sym_1850, h]) fun u v => u ≠ v
    have aux_sym_864 := aux_eq_lem_7317 g hloc
    have wrap := aux_le_lem_4354 (V := fun ω => S (T ω)) hX
      (AuxNs1721.aux_lem_22720 h_step_1663 fun ω ω' h => by simp only [h]) hS
    refine (AuxNs1721.aux_le_lem_2945 (aux_sym_864.trans_le h_step_24605)
      (wrap.trans (aux_le_lem_1478 (by linarith) hQ))
      fun ω h₁ h₂ => ?_).trans (aux_le_lem_10662 aux_sym_5952)
    simp only [not_not, aux_decl_574, Function.comp_apply] at h₁ h₂ ⊢
    have hx : X (g.1.symm ω) = X ω + ((S (T ω) : ℤ) : ZMod Q) := congrFun h_step_40088 ω
    simp only [aux_sym_4713, aux_sym_1850] at h₁ h₂ ⊢
    rw [h₁, hx]
    rw [show (((X ω + ((S (T ω) : ℤ) : ZMod Q)).val : ℕ) : ℤ) = ((X ω).val : ℤ) + S (T ω) from h₂]
    push_cast
    ring
  · have h₀ := aux_sym_3679 E₀ h_step_35869 (h_step_24605.trans h_step_39318)
    have h_step_23599 : (fun ω => aux_sym_27 p j ((fun ω => aux_decl_574 g E₀ ω - ((S (T ω) : ℤ) : ZMod (p ^ n))) ω) +
        ((S (T ω) : ℤ) : ZMod (p ^ j))) = aux_decl_574 g (aux_sym_27 p j ∘ E₀) := funext fun ω => by
      simp only [zmod_eq_lem_170 hjn, map_sub, map_intCast, sub_add_cancel, aux_decl_574, Function.comp_apply]
    rw [h_step_23599, ← hy g _ (h_step_35869.comp (zmod_lem_146 hjn)), _root_.dist_smul]
    exact h₀

private theorem of_zmod_dist_lem_10 (ρ : ℝ≥0) (hX : AuxNs2909 X) (hjn : j ≤ n) (aux_sym_5952 : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q) (hy : Eqv y)
    (aux_sym_3679 : ∀ E : aux_sym_1797 → ZMod (p ^ n), AuxNs2909 E → aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 _ (aux_sym_1850 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) :
    AuxStruct325 X id (ρ • a) j m J (2 * ρ * e) := by
  intro Γ T S hT hS
  obtain ⟨g, hg, E, -, -, h₁, h₂⟩ := zmod_le_lem_22 hX hT (fun ω => (hS ω).1) hjn aux_sym_5952 hm hQ hy aux_sym_3679
  refine ⟨g, hg, ?_⟩
  have zero : (fun ω => aux_sym_27 p j (E ω) + ((S (T ω) : ℤ) : ZMod (p ^ j))) = aux_sym_27 p j ∘ E :=
      funext fun ω => by
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast (hS ω).2), add_zero]
    rfl
  rw [zero] at h₂
  rw [nnreal_eq_lem_4 W g ρ a, aux_sym_9889]
  have := (dist_triangle (g • a) (y.up n E) a).trans (add_le_add h₂ (dist_comm a _ ▸ h₁))
  calc (ρ : ℝ) * dist (g • a) a ≤ ρ * (e + e) := by gcongr
    _ = 2 * ρ * e := by ring

private theorem of_zmod_dist_lem_4 (ρ : ℝ≥0) (hX : AuxNs2909 X) (hjn : j ≤ n) (aux_sym_5952 : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q) (hy : Eqv y)
    (aux_sym_3679 : ∀ E : aux_sym_1797 → ZMod (p ^ n), AuxNs2909 E → aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 _ (aux_sym_1850 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) {q : aux_sym_6687 W j} {b : ℝ} (hq : distDef_23 b y q) :
    aux_sym_6592 X id (ρ • a) (fun E => ρ • q E) m J (ρ * (b + 2 * e)) := by
  intro Γ T S hT hS hB
  obtain ⟨g, hg, E, hE, h_step_53596, h₁, h₂⟩ := zmod_le_lem_22 hX hT hS hjn aux_sym_5952 hm hQ hy aux_sym_3679
  refine ⟨g, hg, ?_⟩
  have hind : Indep (aux_sym_27 p j ∘ E) (aux_sym_4713 (p ^ j) (S ∘ T)) :=
    AuxNs1721.aux_lem_28188 (AuxNs1721.aux_lem_22720 h_step_53596 fun ω ω' h => by simp [aux_sym_4713, h])
      fun ω ω' h => by simp [h]
  have hle := hq _ _ (AuxNs1721.aux_lem_10183 (hE.comp (zmod_lem_146 hjn)) hB hind)
  rw [nnreal_eq_lem_4 W g ρ a, ← aux_sym_7451, ← aux_sym_7451, aux_sym_9889]
  gcongr
  set B := aux_sym_4713 (p ^ j) (S ∘ T)
  calc dist (g • a ⊞₂ q B) (a ⊞₂ q B)
      ≤ dist (g • a ⊞₂ q B) (y (fun ω => (aux_sym_27 p j ∘ E) ω + B ω) ⊞₂ q B) +
        dist (y (fun ω => (aux_sym_27 p j ∘ E) ω + B ω) ⊞₂ q B) (y (aux_sym_27 p j ∘ E) ⊞₂ q B) +
        dist (y (aux_sym_27 p j ∘ E) ⊞₂ q B) (a ⊞₂ q B) := dist_triangle4 _ _ _ _
    _ ≤ e + b + e :=
        add_le_add (add_le_add ((dist_le_lem_191 _ _ _).trans h₂) hle)
          ((dist_le_lem_191 _ _ _).trans (dist_comm a _ ▸ h₁))
    _ = b + 2 * e := by ring

private theorem aux_lem_16412 (h_step_22599 : auxDef_7960) [W.IsDense] {l θ R ρ : ℝ≥0} {t : ℝ}
    (hN : AuxNs4519 p n l θ R t J)
    (hX : AuxNs2909 X) (hjn : j ≤ n) (aux_sym_5952 : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q)
    (aux_sym_3679 : ∀ E : aux_sym_1797 → ZMod (p ^ n), AuxNs2909 E → aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 _ (aux_sym_1850 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) {r : aux_sym_6687 W j} {c : ℝ} (hr : Eqv r) (h_step_26005 : Le r fun E => l • aux_sym_9505 W E)
    (hc : distDef_23 c r fun E => ρ • y E) : aux_sym_9554 X id (ρ • a) r (c + 2 * ρ * e + 1) := by
  intro E hE h_step_37732
  obtain ⟨E₁, h_step_20940, -, h_step_55347⟩ := zmod_le_lem_24 hX h_step_37732.symm (by linarith) hm hQ
  obtain ⟨h, h_step_36846, hind⟩ := h_step_22599 (T := X) (Z := E) (E := E₁) h_step_37732.symm h_step_20940.1
  set E₀ := aux_decl_574 h E₁ with h_step_44088
  have h_step_35869 : AuxNs2909 E₀ := h_step_20940.aux_decl_574 h
  have h_step_24605 : aux_sym_297 (fun ω => E₀ ω ≠ aux_sym_4713 _ (aux_sym_1850 X) ω) ≤ J⁻¹ ^ 5 := by
    have hloc : Loc fun ω => E₁ ω ≠ aux_sym_4713 _ (aux_sym_1850 X) ω :=
      AuxNs325.aux_sym_9630 h_step_20940.1 (hX.1.aux_decl_1006 fun ω ω' h => by simp [aux_sym_4713, aux_sym_1850, h]) fun u v => u ≠ v
    refine le_trans (le_of_eq ?_) ((aux_eq_lem_7317 h hloc).trans_le h_step_55347)
    refine AuxNs1721.aux_eq_lem_4678 fun ω => ?_
    have hx : X (h.1.symm ω) = X ω := congrFun h_step_36846 ω
    simp only [h_step_44088, aux_decl_574, Function.comp_apply, aux_sym_4713, aux_sym_1850, hx]
  have h_step_39318 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
    have := aux_le_lem_10662 aux_sym_5952
    have : 0 ≤ J⁻¹ ^ 5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  set D := aux_sym_27 p j ∘ E₀
  have hD : AuxNs2909 D := h_step_35869.comp (zmod_lem_146 hjn)
  have h_step_53596 : Indep E (aux_sym_352 E₀ X) := hind.symm
  have h_step_18188 := AuxNs1721.shift (f := fun ω => (((id (X ω)).val : ZMod (p ^ j)))) hE h_step_53596
    fun ω ω' h => by simp only [Prod.mk.injEq] at h; simp [h.2]
  have h_step_33768 := AuxNs1721.shift (f := D) hE h_step_53596 fun ω ω' h => by
    simp only [Prod.mk.injEq] at h; simp [D, h.1]
  have h_step_16059 : AuxNs2909 (aux_sym_352 E D) :=
    AuxNs1721.aux_lem_10183 hE hD (AuxNs1721.aux_lem_22720 h_step_53596 fun ω ω' h => by
      simp only [Prod.mk.injEq] at h; simp [D, h.1])
  have hτ : (2 : ℝ) * J⁻¹ ^ 3 ≤ 1 / 2 := by
    have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) aux_sym_5952
    have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
    nlinarith [pow_le_pow_left₀ h0 h1 3]
  have aux_sym_5417 : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    have hp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    obtain ⟨h_step_1308, -, hJt⟩ := hN.aux_sym_6188
    calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
      _ ≤ J := h_step_1308.trans hJt
  have h_step_26612 : AuxNs4543 (ZMod (p ^ j)) (2 * J⁻¹ ^ 3)
      (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
    refine ⟨hτ, ?_⟩
    have : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
    gcongr
  have h_step_43093 : aux_sym_297 (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j))) ≠ E ω + D ω) ≤
      2 * J⁻¹ ^ 3 := by
    have pt : ∀ ω, E ω + (((id (X ω)).val : ZMod (p ^ j))) ≠ E ω + D ω → E₀ ω ≠ aux_sym_4713 _ (aux_sym_1850 X) ω := by
      intro ω aux_sym_8036 heq
      refine aux_sym_8036 ?_
      simp only [D, Function.comp_apply, heq, aux_sym_4713, aux_sym_1850, zmod_eq_lem_170 hjn, map_intCast, id]
      push_cast
      rfl
    refine (AuxNs1721.aux_le_lem_3747 pt).trans (h_step_24605.trans ?_)
    · have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) aux_sym_5952
      have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
      have : J⁻¹ ^ 5 = J⁻¹ ^ 3 * (J⁻¹ * J⁻¹) := by ring
      nlinarith [pow_nonneg h0 3, mul_nonneg h0 h0]
  have hF := h_step_26612.aux_sym_8290 hr h_step_26005 h_step_18188.1 h_step_33768.1 h_step_43093
  have hl : (l : ℝ) * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) ≤ 1 := by
    have := hN.aux_sym_2300
    have : 0 ≤ (l : ℝ) * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by positivity
    nlinarith
  have ha : dist (ρ • a) (ρ • y D) ≤ ρ * e := by
    rw [aux_sym_9889]
    exact mul_le_mul_of_nonneg_left (aux_sym_3679 E₀ h_step_35869 (h_step_24605.trans h_step_39318)) ρ.2
  have h_step_36264 := hc E D h_step_16059
  calc dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a) (r E ⊞₂ ρ • a)
      ≤ dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a)
          (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D) +
        dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D)
          (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) +
        dist (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) (r E ⊞₂ ρ • y D) +
        dist (r E ⊞₂ ρ • y D) (r E ⊞₂ ρ • a) := by
        linarith [dist_triangle4 (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a)
          (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D)
          (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) (r E ⊞₂ ρ • y D),
          dist_triangle (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a)
              (r E ⊞₂ ρ • y D)
            (r E ⊞₂ ρ • a)]
    _ ≤ ρ * e + 1 + c + ρ * e :=
        add_le_add (add_le_add (add_le_add ((dist_lem_17 _ _ _).trans ha)
          ((dist_le_lem_191 _ _ _).trans (hF.trans hl))) h_step_36264)
          ((dist_lem_17 _ _ _).trans (dist_comm (ρ • a) _ ▸ ha))
    _ = c + 2 * ρ * e + 1 := by ring

theorem aux_lem_21218 (h_step_22599 : auxDef_7960) : zmodPrimeDistDef_5 := by
  intro p _ _ W _ n j Q _ l θ R ρ t J m e X a y hN hjn h_step_24114 hy aux_sym_6094 aux_sym_3679
  have aux_sym_5952 : 16 ≤ J := by obtain ⟨-, h4, aux_sym_5952⟩ := hN.aux_sym_6188; nlinarith
  have hX : AuxNs2909 X := h_step_24114.aux_sym_4795
  obtain ⟨-, hQ, -⟩ := h_step_24114.size
  exact ⟨of_zmod_dist_lem_10 ρ hX hjn aux_sym_5952 aux_sym_6094 hQ hy aux_sym_3679, fun r c hr h_step_26005 hc =>
      aux_lem_16412 h_step_22599 hN hX hjn aux_sym_5952 aux_sym_6094 hQ aux_sym_3679 hr h_step_26005 hc,
    fun q b hq => of_zmod_dist_lem_4 ρ hX hjn aux_sym_5952 aux_sym_6094 hQ hy aux_sym_3679 hq⟩

end aux_sym_5167.E.AuxNs6906

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

namespace AuxNs1867
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} {η : ℝ}
  {l : ℝ≥0} {n : ℕ}

theorem aux_decl_713 (h : aux_sym_1256.aux_sym_5591 p η l) (L : AuxNs896 D η l) (i : Fin n) :
    AuxStruct273 (fun A : aux_sym_1797 → ZMod (p ^ n) => aux_sym_2232 η l • (L.G (n - i)).up n A) ∧
      Le (fun A : aux_sym_1797 → ZMod (p ^ n) => aux_sym_2232 η l • (L.G (n - i)).up n A) fun A =>
          aux_sym_2232 η l • aux_sym_9505 W A := by
  obtain ⟨aux_sym_2841, -, le, -⟩ := aux_sym_8606.zmod_lt_lem_8 h (L.good (n - i)) (Nat.sub_le n i)
  exact ⟨⟨fun g E hE => by rw [smul_comm, aux_sym_2841.eqv g E hE], fun E hE => (aux_sym_2841.aux_sym_3123 E hE).smul _⟩,
      le.smul _⟩

theorem aux_lem_17913 (h : aux_sym_1256.aux_sym_5591 p η l) (L : AuxNs896 D η l) : Eqv (aux_sym_1233 L n) :=
  fun g E hE => by
  rw [aux_sym_1233, aux_sym_1233, eq_of_finset_lem_52]
  exact aux_eq_lem_11186 fun i _ => (aux_decl_713 h L i).1.eqv g _
      (((aux_iff_lem_1763 (E := fun i ω => E ω i)).1 hE).1 i)

theorem aux_lem_31116 (h : aux_sym_1256.aux_sym_5591 p η l) (L : AuxNs896 D η l) : Le (aux_sym_1233 L n) fun E =>
    aux_sym_2232 η l • aux_sym_9505 W E :=
    fun E E' hE => by
  have aux_sym_1882 : AuxNs2909 fun ω (i : Fin n) => (E ω i, E' ω i) :=
    aux_sym_1069.aux_lem_17925 hE (Equiv.arrowProdEquivProdArrow _ _ _).symm
  obtain ⟨aux_sym_4795, ind⟩ := (aux_iff_lem_1763 (E := fun i ω => (E ω i, E' ω i))).1 aux_sym_1882
  have one := fun i => aux_sym_3104.1 (aux_sym_4795 i)
  have aux_sym_864 := fun i => AuxNs1721.shift (one i).1 (one i).2.2
      (AuxNs1721.aux_lem_22342 (fun ω => E' ω i))
  beta_reduce
  rw [eq_of_finset_lem_384 (W := W) (e := fun i ω => E' ω i) (aux_sym_3104.1 hE).2.1 Finset.univ (Z := E')
    fun ω ω' => by simp [funext_iff]]
  have split : ∀ A : aux_sym_1797 → Fin n → ZMod (p ^ n),
      (∀ i, AuxNs2909 (fun ω => A ω i) ∧ Indep (fun ω => A ω i) (fun ω => E' ω i) ∧
      auxDef_10189 (fun ω => A ω i) fun ω => (E ω i, E' ω i)) →
      aux_sym_1233 L n A ⊞₂ aux_sym_2232 η l • aux_sym_4518 Finset.univ (fun i => aux_sym_9505 W fun ω => E' ω i) =
        aux_sym_4518 Finset.univ fun i : Fin n =>
            aux_sym_2232 η l • (L.G (n - i)).up n (fun ω => A ω i) ⊞₂ aux_sym_2232 η l • aux_sym_9505 W fun ω => E' ω i :=
    fun A hA => by
    have hx := fun i => (aux_decl_713 h L i).1.eqv.aux_sym_35 (hA i).1
    have hV := fun i => aux_sym_9660 (W := W) (one i).2.1.1
    refine finset_eq_of_nnreal_lem_10 ind (fun i => ⟨(aux_decl_713 h L i).1.aux_sym_3123 _ (hA i).1, (hx i).mono (hA i).2.2⟩)
      (fun i => ⟨aux_lem_13361 (one i).2.1.1, (hV i).mono (AuxNs1721.aux_sym_2975 _ _)⟩) (fun i => ?_) _
    exact (aux_eq_lem_716 (hA i).2.1 ((aux_decl_713 h L i).1.aux_sym_3123 _ (hA i).1) (hx i) (hV i)).2
        (aux_lem_13361 (one i).2.1.1)
  rw [split (fun ω => E ω + E' ω) fun i => ⟨(aux_sym_864 i).1, (aux_sym_864 i).2, fun _ _ e => by
      simp only [Prod.mk.injEq] at e; simp only [Pi.add_apply, e.1, e.2]⟩,
    split E fun i => ⟨(one i).1, (one i).2.2, AuxNs1721.aux_sym_10186 _ _⟩]
  exact aux_eq_lem_11186 fun i _ => eq_of_nnreal_lem_301 (aux_decl_713 h L i).1.eqv (aux_decl_713 h L i).2 (one i).1
      (one i).2.2 id

end AuxNs1867

theorem aux_lem_7343 : AuxNs1867 := by
  intro p _ _ W _ n l θ R t J η D L q _ ch I _ h _ _ hI E hE hind
  have names : auxDef_10189 (fun ω (i : Fin n) => ch.X i ω) (aux_sym_9859 I) := fun ω ω' e => funext fun i => by
    have := congrFun e ⟨ch.name i, hI i i.2⟩
    show ((ω (ch.name i) : ℕ) : ZMod (q i)) = ((ω' (ch.name i) : ℕ) : ZMod (q i))
    rw [show ω (ch.name i) = ω' (ch.name i) from this]
  refine (dist_eq_zero.2 ?_).le
  exact eq_of_nnreal_lem_301 (AuxNs1867.aux_lem_17913 h L) (AuxNs1867.aux_lem_31116 h L) hE
      (hind.mono (AuxNs1721.aux_lem_22342 E) names)
    fun z i => (((z i).val : ℤ) : ZMod (p ^ n))

end aux_sym_5167.E.AuxNs6906

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

theorem aux_lem_30806 : primeFinsetDef_18 := by
  intro p _ _ W _ σ Γ _ _ Z x s i aux_sym_5944 hx hi
  obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 aux_sym_5944 hx
  rw [← eq_of_finset_lem_289 h_step_11735 (s.notMem_erase i) fun j _ => hmem j, Finset.insert_erase hi]

end aux_sym_5167.E.AuxNs6906

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

theorem aux_lem_28750 : zmodPrimeNnrealDef_2 := by
  intro p _ _ W _ n j k l η Δ D L c E Z y h hj hc hE hi hy α s
  have hc' : Function.Injective fun i => ((c i : ℤ) : AlgebraicClosure (ZMod p)) := fun i i' e =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa using e))
  have h_step_42058 : AuxNs2909 (aux_sym_27 p j ∘ E) := hE.comp (zmod_lem_146 hj)
  have hi' : Indep (aux_sym_27 p j ∘ E) Z := hi.mono (fun _ _ e => congrArg (aux_sym_27 p j) e) fun _ _ e => e
  obtain ⟨B, hB, hZ'⟩ := h_step_42058.aux_lem_17258 hi'
  have hG := L.good j
  have aux_sym_2841 : AuxStruct273 (AuxStruct245 D η l j) := of_nnreal_lem_153 fun _ =>
      (aux_sym_5666.const 1).aux_sym_60 (aux_sym_9561 (p := p) η l).1
  obtain ⟨aux_sym_2786, aux_sym_3123, on, -⟩ := aux_sym_158 ⟨hG.aux_sym_2841.aux_sym_3123 _ h_step_42058, (hG.aux_sym_2841.eqv.aux_sym_35 h_step_42058).on hB.ge⟩
    ⟨aux_sym_2841.aux_sym_3123 _ h_step_42058, (aux_sym_2841.eqv.aux_sym_35 h_step_42058).on hB.ge⟩ ((hG.aux_sym_292 h h_step_42058).1.trans hB.top.symm)
  have keep := nnreal_eq_lem_75 p hc' aux_sym_2786 (fun v =>
      (aux_eq_zero_lem_1848 aux_sym_2786 ⟨hG.aux_sym_2841.aux_sym_3123 _ h_step_42058, (hG.aux_sym_2841.eqv.aux_sym_35 h_step_42058).on hB.ge⟩
    ⟨aux_sym_3123, on⟩ ((hy v).aux_sym_90 hZ')).1) α s
  simp only [aux_sym_6687.up, aux_sym_7494 (α • _), aux_sym_7494 (((k : ℝ≥0) * α) • _)]
  exact keep

end aux_sym_5167.E.AuxNs6906

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_4249.aux_sym_1256.aux_sym_5838 aux_sym_4249.aux_sym_1256.AuxNs4037 aux_sym_10020

theorem aux_lem_7234 : zmodPrimeDistDef := by
  intro p _ _ W _ n j k l η Δ D L c E₁ E₂ Z y x h hj hk hc hE hi hy hx s
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hj' : j + 1 ≤ n := hj
  have h_step_22304 : ((L.G j).up (j + 1)).up n = (L.G j).up n := aux_lem_7278 j.le_succ hj' _
  have shift : AuxNs2008 (aux_sym_6687.mul (aux_sym_2232 η l) ((L.G (j + 1)).up n))
      (aux_sym_6687.mul (aux_sym_2232 η l) ((L.G j).up n)) := by
    refine AuxNs2008.smul (fun L₁ L₂ hL => ?_) _
    rw [← h_step_22304]
    exact aux_eq_lem_6288 hj' (fun _ _ hL' => by simpa only [one_smul] using hG'.shift h hG le_rfl hL') hL
  have label : ∀ t : ℤ, aux_sym_5829 (aux_sym_6687.mul (aux_sym_2232 η l) ((L.G (j + 1)).up n))
      (aux_sym_6687.mul (aux_sym_2232 η l) ((L.G j).up n)) E₁ E₂
      (aux_sym_118 p t) = x t := fun t => (shift.eq_of_zmod_lem_144 hE t).trans (hx t).symm
  have aux_sym_5807 : aux_sym_5829 (aux_sym_6687.mul (aux_sym_2232 η l) ((L.G (j + 1)).up n)) (aux_sym_6687.mul (aux_sym_2232 η l) ((L.G j).up n)) E₁ E₂ =
      aux_sym_5829 (aux_sym_6687.mul (aux_sym_2232 η l) (L.G (j + 1))) (aux_sym_6687.mul (aux_sym_2232 η l) ((L.G j).up (j + 1)))
        (aux_sym_27 p (j + 1) ∘ E₁) (aux_sym_27 p (j + 1) ∘ E₂) := by
    rw [← eq_of_zmod_lem_239 hj', ← h_step_22304]
  have u := aux_lem_10117 hj' hj' hE
  have low : auxDef_10189 (aux_sym_352 (aux_sym_27 p (j + 1) ∘ E₁) (aux_sym_27 p (j + 1) ∘ E₂)) (aux_sym_352 E₁ E₂) := fun _ _ e =>
    congrArg (fun a : ZMod (p ^ n) × ZMod (p ^ n) => (aux_sym_27 p (j + 1) a.1, aux_sym_27 p (j + 1) a.2)) e
  have ext := (aux_injective_lem_112 hc).extend_apply y fun _ => 0
  have hq := hG'.smul h hG (aux_sym_2232 η l)
  rw [mul_one] at hq
  refine ⟨?_, ?_⟩
  · rw [eq_of_zmod_lem_11 (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label (c v)) (ext v),
      eq_of_zmod_lem_11 fun v => label (c v), eq_of_zmod_lem_11 ext, aux_sym_5807]
    refine hq.of_zmod_lem_119 h hG u _ (hi.mono low fun _ _ e => e) _ (fun v aux_sym_6589 => ?_) _
    obtain ⟨i, rfl⟩ : ∃ i, aux_sym_118 p (c i) = v := by simpa [aux_decl_114] using aux_sym_6589
    exact (ext i).symm ▸ hy i
  · have hk' : 2 * Real.exp (aux_sym_197 η) ≤ ((aux_decl_114 p c).card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
      have e := h.aux_sym_5122.2.2
      have aux_sym_755 := h.aux_sym_2271
      have aux_sym_3657 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      rw [card_eq_lem_126 hc, NNReal.coe_one, mul_one]
      linarith
    have aux_sym_4646 := (hG'.nnreal_of_exp_card_lem h hG u (aux_decl_114 p c) le_rfl hk' (aux_sym_118 p s)).2.1
    have aux_sym_1626 : (fun v => (lo η l).toNNReal • aux_sym_5829 (fun E => (1 - 1 : ℝ≥0) • (L.G j).up (j + 1) E ⊞₂
        (1 : ℝ≥0) • L.G (j + 1) E) ((L.G j).up (j + 1)) (aux_sym_27 p (j + 1) ∘ E₁)
            (aux_sym_27 p (j + 1) ∘ E₂) v) =
        aux_sym_5829 (aux_sym_6687.mul (aux_sym_2232 η l) (L.G (j + 1))) (aux_sym_6687.mul (aux_sym_2232 η l) ((L.G j).up (j + 1)))
          (aux_sym_27 p (j + 1) ∘ E₁) (aux_sym_27 p (j + 1) ∘ E₂) := funext fun v => by
      simp only [aux_sym_5829, tsub_self, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_3680, one_smul, aux_sym_7451, aux_sym_2232]
    rw [eq_of_zmod_lem_11 fun v => label (c v), ← label s, aux_sym_5807, ← aux_sym_1626]
    rw [card_eq_lem_126 hc] at aux_sym_4646
    exact aux_sym_4646

end aux_sym_5167.E.AuxNs6906

end

end
