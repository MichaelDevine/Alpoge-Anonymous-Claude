module
public import Proofs.Weierstrass.WeierstrassMatrixLinIndep2

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs3489

open aux_sym_4157 Real Module Matrix Complex
open scoped Classical

namespace AuxNs6721

noncomputable def aux_sym_8733 (Λ : PeriodPair) (v : Fin 2 → ℤ) : ℂ := v 0 * Λ.ω₁ + v 1 * Λ.ω₂

theorem aux_ne_zero_lem_159 (Λ : PeriodPair) {v : Fin 2 → ℤ} (aux_sym_6589 : v ≠ 0) : aux_sym_8733 Λ v ≠ 0 := by
  intro h
  have h2 := (LinearIndependent.pair_iff.mp Λ.indep) (v 0 : ℝ) (v 1 : ℝ)
    (by simpa [Complex.real_smul, aux_sym_8733] using h)
  apply aux_sym_6589
  funext i
  fin_cases i
  · exact_mod_cast h2.1
  · exact_mod_cast h2.2

noncomputable def auxDef_6008 (Λ : PeriodPair) : (Fin 2 → ℤ) ≃ Λ.lattice :=
  Λ.latticeBasis.equivFun.symm.toEquiv

theorem complex_eq_lem_226 (Λ : PeriodPair) (v : Fin 2 → ℤ) :
    ((auxDef_6008 Λ v : Λ.lattice) : ℂ) = aux_sym_8733 Λ v := by
  simp [auxDef_6008, aux_sym_8733, Basis.equivFun_symm_apply, Fin.sum_univ_two, zsmul_eq_mul]

def zmodDef_72 (p : ℕ) (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ) : Fin 2 → ℤ :=
  fun i => ((a i).val : ℤ) - p * m i

theorem aux_sym_4766 (p : ℕ) [NeZero p] (Λ : PeriodPair) (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ) :
    aux_sym_728 Λ a - aux_sym_8733 Λ m = aux_sym_8733 Λ (zmodDef_72 p a m) / p := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [aux_sym_728, aux_sym_8733, zmodDef_72]
  field_simp
  push_cast
  ring

theorem eq_of_zmod_lem_258 {p : ℕ} [NeZero p] {x y : ZMod p} {m n : ℤ}
    (h : (x.val : ℤ) - p * m = y.val - p * n) : x = y ∧ m = n := by
  have hx : (x.val : ℤ) < p := by exact_mod_cast ZMod.val_lt x
  have hy : (y.val : ℤ) < p := by exact_mod_cast ZMod.val_lt y
  have hp : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hmn : m = n := by
    rcases lt_trichotomy m n with h1 | h1 | h1
    · have : m + 1 ≤ n := h1
      nlinarith
    · exact h1
    · have : n + 1 ≤ m := h1
      nlinarith
  subst hmn
  refine ⟨ZMod.val_injective p ?_, rfl⟩
  have : (x.val : ℤ) = y.val := by linarith
  exact_mod_cast this

theorem ne_zero_of_zmod_lem_2 {p : ℕ} [NeZero p] {a : Fin 2 → ZMod p} (ha : a ≠ 0) (m : Fin 2 → ℤ) :
    zmodDef_72 p a m ≠ 0 := by
  intro h
  apply ha
  funext i
  have hi := congrFun h i
  simp only [zmodDef_72, Pi.zero_apply] at hi
  exact (eq_of_zmod_lem_258 (p := p) (x := a i) (y := 0) (m := m i) (n := 0) (by
    rw [ZMod.val_zero]; push_cast; linarith)).1

theorem zmod_injective_lem_7 (p : ℕ) [NeZero p] :
    Function.Injective fun x : (Fin 2 → ZMod p) × (Fin 2 → ℤ) => zmodDef_72 p x.1 x.2 := by
  rintro ⟨a, m⟩ ⟨b, n⟩ h
  have hi : ∀ i, a i = b i ∧ m i = n i := fun i => eq_of_zmod_lem_258 (congrFun h i)
  simp only [Prod.mk.injEq]
  exact ⟨funext fun i => (hi i).1, funext fun i => (hi i).2⟩

noncomputable def aux_sym_257 (Λ : PeriodPair) (v : Fin 2 → ℤ) : ℝ :=
  if (1 : ℝ) ≤ ‖v‖ then ‖v 0 * Λ.ω₁ + v 1 * Λ.ω₂‖⁻¹ ^ 4 else 0

theorem aux_le_lem_70 (Λ : PeriodPair) (v : Fin 2 → ℤ) : 0 ≤ aux_sym_257 Λ v := by
  unfold aux_sym_257; split_ifs <;> positivity

theorem norm_eq_lem_54 (Λ : PeriodPair) {v : Fin 2 → ℤ} (aux_sym_6589 : v ≠ 0) :
    aux_sym_257 Λ v = ‖aux_sym_8733 Λ v‖⁻¹ ^ 4 := by
  have h1 : (1 : ℝ) ≤ ‖v‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp aux_sym_6589
    have hi' : (1 : ℝ) ≤ |(v i : ℝ)| := by
      have : 1 ≤ |v i| := Int.one_le_abs hi
      exact_mod_cast this
    calc (1 : ℝ) ≤ |(v i : ℝ)| := hi'
      _ = ‖v i‖ := (Int.norm_eq_abs _).symm
      _ ≤ ‖v‖ := norm_le_pi_norm v i
  simp [aux_sym_257, h1, aux_sym_8733]

theorem aux_lem_26066 (Λ : PeriodPair) : Summable (aux_sym_257 Λ) := by
  have hL : Summable fun z : Λ.lattice => ‖z‖ ^ (-4 : ℤ) :=
    ZLattice.summable_norm_zpow Λ.lattice (-4) (by simp)
  have hc : Summable fun v : Fin 2 → ℤ => ‖aux_sym_8733 Λ v‖ ^ (-4 : ℤ) := by
    have := (auxDef_6008 Λ).summable_iff.mpr hL
    refine this.congr fun v => ?_
    simp [Function.comp, complex_eq_lem_226]
  refine Summable.of_nonneg_of_le (aux_le_lem_70 Λ) (fun v => ?_) hc
  unfold aux_sym_257
  split_ifs
  · simp [aux_sym_8733, _root_.zpow_neg, inv_pow]
  · positivity

theorem injective_of_zmod_lem_5 (p : ℕ) [NeZero p] (a : Fin 2 → ZMod p) :
    Function.Injective (zmodDef_72 p a) := fun m n h =>
  congrArg Prod.snd (zmod_injective_lem_7 p (a₁ := (a, m)) (a₂ := (a, n)) h)

theorem aux_lem_27505 (hS : AuxNs6815) (p : ℕ) [NeZero p] (Λ : PeriodPair) {a : Fin 2 → ZMod p}
    (ha : a ≠ 0) : ‖6 * Λ.weierstrassP (aux_sym_728 Λ a) ^ 2 - Λ.g₂ / 2‖ ≤
      6 * p ^ 4 * ∑' m, aux_sym_257 Λ (zmodDef_72 p a m) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hz : aux_sym_728 Λ a ∉ Λ.lattice := by
    intro hz
    obtain ⟨m, hm⟩ := (auxDef_6008 Λ).surjective ⟨_, hz⟩
    have h1 : aux_sym_728 Λ a - aux_sym_8733 Λ m = 0 := by
      rw [← complex_eq_lem_226, hm, sub_self]
    rw [aux_sym_4766] at h1
    exact div_ne_zero (aux_ne_zero_lem_159 Λ (ne_zero_of_zmod_lem_2 ha m)) hp h1
  have hsum := (auxDef_6008 Λ).hasSum_iff.mpr (hS Λ _ hz)
  have h_step_12338 : ∀ m, ‖((fun ω : Λ.lattice => 6 / (aux_sym_728 Λ a - ω) ^ 4) ∘ auxDef_6008 Λ) m‖ =
      6 * p ^ 4 * aux_sym_257 Λ (zmodDef_72 p a m) := by
    intro m
    have hL := aux_ne_zero_lem_159 Λ (ne_zero_of_zmod_lem_2 ha m)
    simp only [Function.comp, complex_eq_lem_226]
    rw [aux_sym_4766, norm_eq_lem_54 Λ (ne_zero_of_zmod_lem_2 ha m)]
    have hn : ‖aux_sym_8733 Λ (zmodDef_72 p a m)‖ ≠ 0 := norm_ne_zero_iff.mpr hL
    simp only [div_pow, norm_div, norm_pow, Complex.norm_natCast, inv_pow]
    norm_num
    field_simp
  have h_step_968 : Summable fun m => 6 * (p : ℝ) ^ 4 * aux_sym_257 Λ (zmodDef_72 p a m) :=
    ((aux_lem_26066 Λ).comp_injective (injective_of_zmod_lem_5 p a)).mul_left _
  rw [← hsum.tsum_eq, ← tsum_mul_left]
  calc _ ≤ ∑' m, ‖((fun ω : Λ.lattice => 6 / (aux_sym_728 Λ a - ω) ^ 4) ∘ auxDef_6008 Λ) m‖ :=
        norm_tsum_le_tsum_norm (h_step_968.congr fun m => (h_step_12338 m).symm)
    _ = _ := tsum_congr h_step_12338

theorem aux_lem_29263 (p : ℕ) [NeZero p] (Λ : PeriodPair) (s : Finset (Fin 2 → ZMod p)) :
    ∑ a ∈ s, ∑' m, aux_sym_257 Λ (zmodDef_72 p a m) ≤ ∑' v, aux_sym_257 Λ v := by
  have hinj : Function.Injective fun x : s × (Fin 2 → ℤ) => zmodDef_72 p x.1.1 x.2 := by
    intro x y h
    have := zmod_injective_lem_7 p (a₁ := (x.1.1, x.2)) (a₂ := (y.1.1, y.2)) h
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (Subtype.ext this.1) this.2
  have hG : Summable fun x : s × (Fin 2 → ℤ) => aux_sym_257 Λ (zmodDef_72 p x.1.1 x.2) :=
    (aux_lem_26066 Λ).comp_injective hinj
  calc ∑ a ∈ s, ∑' m, aux_sym_257 Λ (zmodDef_72 p a m)
      = ∑' x : s × (Fin 2 → ℤ), aux_sym_257 Λ (zmodDef_72 p x.1.1 x.2) := by
        rw [hG.tsum_prod' (fun b => hG.prod_factor b), tsum_fintype]
        exact (Finset.sum_coe_sort s fun a => ∑' m, aux_sym_257 Λ (zmodDef_72 p a m)).symm
    _ ≤ _ := tsum_comp_le_tsum_of_inj (aux_lem_26066 Λ) (aux_le_lem_70 Λ) hinj

end AuxNs6721

open AuxNs6721 in
theorem aux_lem_14265 : auxDef_359 := by
  intro h_step_4434 h_step_28819 p _ Λ s hΛ hs
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hw : ∑' v, aux_sym_257 Λ v ≤ 30 / ‖Λ.ω₁‖ ^ 4 :=
    le_of_le_of_eq ((h_step_4434 Λ hΛ).2 1 le_rfl) (by ring)
  calc ∑ a ∈ s, ‖6 * Λ.weierstrassP (aux_sym_728 Λ a) ^ 2 - Λ.g₂ / 2‖
      ≤ ∑ a ∈ s, 6 * (p : ℝ) ^ 4 * ∑' m, aux_sym_257 Λ (zmodDef_72 p a m) :=
        Finset.sum_le_sum fun a ha => aux_lem_27505 h_step_28819 p Λ fun h => hs (h ▸ ha)
    _ = 6 * (p : ℝ) ^ 4 * ∑ a ∈ s, ∑' m, aux_sym_257 Λ (zmodDef_72 p a m) := (Finset.mul_sum _ _ _).symm
    _ ≤ 6 * (p : ℝ) ^ 4 * (30 / ‖Λ.ω₁‖ ^ 4) := by
        gcongr
        exact (aux_lem_29263 p Λ s).trans hw
    _ = 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 := by ring

end AuxNs3019.AuxNs6114.AuxNs3489
