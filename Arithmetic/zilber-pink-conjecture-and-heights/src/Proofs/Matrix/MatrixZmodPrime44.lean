module
public import Proofs.Measure.MeasureZmodLog11
import Proofs.Measure.MeasureFilterDistEq14

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs1232
open aux_sym_10020 aux_sym_1256

section Weights
variable {n : ℕ} {σ : Type}
def aux_sym_1114 (n : ℕ) (t : σ → ℝ≥0) : σ × Fin n → ℝ≥0 := fun q => top n (t q.1) q.2

theorem eq_of_nnreal_lem_224 (t : ℝ≥0) (j : Fin (n + 1)) : top (n + 1) t j = if j = Fin.last n then t else 0 := by
  simp only [top, Fin.ext_iff, Fin.val_last, Nat.add_right_cancel_iff]
theorem eq_of_nnreal_lem_228 (s t : σ → ℝ≥0) : aux_sym_1114 n (s + t) = aux_sym_1114 n s + aux_sym_1114 n t := by
  funext q
  simp only [aux_sym_1114, top, Pi.add_apply]
  split_ifs <;> simp
theorem sum_le_lem_17 : ∑ j, top n 1 j ≤ 1 := by
  cases n with
  | zero => simp
  | succ n => simp [eq_of_nnreal_lem_224]
theorem aux_eq_lem_3538 (κ : ℝ) : aux_sym_127 n κ (top n 1) = n * κ := by
  cases n with
  | zero => simp [aux_sym_127]
  | succ n => simp [aux_sym_127, eq_of_nnreal_lem_224, apply_ite (fun x : ℝ≥0 => (x : ℝ)), ite_mul]
theorem sum_eq_of_nnreal_lem_14 [Fintype σ] [DecidableEq σ] (κ : ℝ) (s t : σ → ℝ≥0) :
    ∑ x, ∑ y, (aux_sym_1114 n s x : ℝ) * aux_decl_156 σ n κ x y * aux_sym_1114 n t y = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Fintype.sum_prod_type, aux_sym_1114, eq_of_nnreal_lem_224, aux_decl_156, apply_ite (fun x : ℝ≥0 => (x : ℝ)), NNReal.coe_zero,
      ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Fin.val_last, min_self, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by
      push_cast
      ring
end Weights

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def zeta (ζ : AuxNs5297 W n) (E : aux_sym_1797 → ZMod (p ^ n)) : W.M.F := ζ (fun _ : Unit => E) fun q => top n 1 q.2

omit [NeZero p] in
private theorem aux_sym_6566 {U : W.M.Sub Unit} (hU : U ∈ W.aux_decl_72) : U ∈ W.M.aux_sym_995 W.aux_decl_72 Unit :=
  fun _ hε => ⟨U, AuxStruct26.AuxNs457.gen hU, by rwa [AuxStruct315.aux_sym_5233]⟩
omit [NeZero p] in
private theorem aux_lem_22590 : auxDef_12226 W (0 : W.M.F) := fun t => by
  rw [aux_sym_6440.aux_sym_8603]
  split_ifs
  · exact aux_sym_6566 W.aux_mem_lem_1565
  · exact aux_sym_6566 W.aux_mem_lem_1256
omit [NeZero p] in
theorem of_nnreal_lem_334 (c : ℝ≥0) {Δ : Type} {Z : aux_sym_1797 → Δ} (h : Loc Z) : aux_sym_10166 W Z (aux_sym_5829 W c Z) := by
  refine ⟨fun t => ?_, fun g hg => ?_⟩
  · by_cases hc : c = 0
    · subst hc
      rw [aux_sym_5829, aux_sym_10020.zero_smul']
      exact aux_lem_22590 t
    · rw [aux_sym_5829, aux_sym_6440.aux_sym_10291 hc]
      exact aux_sym_6566 ⟨_, _, aux_lem_15041 h, rfl⟩
  · rw [aux_sym_5829, nnreal_eq_lem_4, ← aux_sym_9505, aux_sym_7913 g h, hg]
omit [NeZero p] in
theorem aux_lem_2502 {Δ : Type} (Z : aux_sym_1797 → Δ) : aux_sym_10166 W Z 0 := ⟨aux_lem_22590, fun g _ => aux_sym_9332 g⟩

variable (h : ZmodDistNnrealStruct ζ κ κ₁ l)
include h

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω)
include hE
theorem aux_eq_zero_lem_1105 : ζ E 0 = 0 := by
  calc ζ E 0 = ζ E ((0 : ℝ≥0) • 0) := by rw [_root_.smul_zero]
    _ = 0 := by rw [h.smul E 0 0 hE, aux_sym_10020.zero_smul']
theorem sum_eq_of_nnreal_lem_21 (s t : σ → ℝ≥0) :
    aux_sym_10020.aux_sym_6129 (ζ E (aux_sym_1114 n s)) (ζ E (aux_sym_1114 n t)) = (∑ α, (s α : ℝ) * t α) * (n * κ) := by rw [h.gram E _ _ hE, sum_eq_of_nnreal_lem_14]
theorem aux_eq_lem_6757 (a b c : σ × Fin n → ℝ≥0) :
    aux_sym_10020.aux_sym_6129 (ζ E a) (ζ E (b + c)) = aux_sym_10020.aux_sym_6129 (ζ E a) (ζ E b) + aux_sym_10020.aux_sym_6129 (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
theorem aux_eq_lem_6764 (α : σ) : ζ E (aux_sym_1114 n (Pi.single α 1)) = zeta ζ (E α) := by
  rw [h.sub E ⟨fun _ : Unit => α, fun _ _ _ => Subsingleton.elim _ _⟩ _ hE]
  · show ζ (fun _ : Unit => E α) (fun q => top n ((Pi.single α (1 : ℝ≥0) : σ → ℝ≥0) α) q.2) = _
    rw [Pi.single_eq_same]
    rfl
  · rintro ⟨β, j⟩ hβ
    have aux_sym_8036 : β ≠ α := fun e => hβ ⟨(), e.symm⟩
    simp [aux_sym_1114, top, aux_sym_8036]

variable {Δ : Type} {Z : aux_sym_1797 → Δ} (hi : Indep (fun ω α => E α ω) Z) {y y' : W.M.F}
include hi
private theorem eq_of_nnreal_lem_345 {u : W.M.F} (hu : aux_sym_10166 W Z u) (c : σ × Fin n → ℝ≥0) :
    aux_sym_10020.aux_sym_2804 (ζ E c ⊞₂ u) ^ 2 = aux_sym_10020.aux_sym_2804 (ζ E c) ^ 2 + aux_sym_10020.aux_sym_2804 u ^ 2 := by
  have := h.prod E Z c 0 u 0 hE hi hu (aux_lem_2502 Z)
  rwa [aux_eq_zero_lem_1105 h hE, aux_sym_10020.aux_sym_4274] at this
theorem eq_of_nnreal_lem_95 (hy : aux_sym_10166 W Z y) (hy' : aux_sym_10166 W Z y') (a b : σ × Fin n → ℝ≥0) :
    aux_sym_10020.aux_sym_6129 (ζ E a ⊞₂ y) (ζ E b ⊞₂ y') = aux_sym_10020.aux_sym_6129 (ζ E a) (ζ E b) + aux_sym_10020.aux_sym_6129 y y' := by
  simp only [aux_sym_10020.aux_sym_6129]
  rw [eq_of_nnreal_lem_345 h hE hi hy, eq_of_nnreal_lem_345 h hE hi hy', h.prod E Z a b y y' hE hi hy hy']
  ring
theorem eq_of_nnreal_lem_43 (hy : aux_sym_10166 W Z y) (a b : σ × Fin n → ℝ≥0) : ζ E a ⊞₂ y ⊞₂ ζ E b = ζ E (a + b) ⊞₂ y := by
  have h0 : aux_sym_10166 W Z (0 : W.M.F) := aux_lem_2502 Z
  have aux_sym_4052 : ∀ c c' (u u' : W.M.F), aux_sym_10166 W Z u → aux_sym_10166 W Z u' →
      aux_sym_10020.aux_sym_6129 (ζ E c ⊞₂ u) (ζ E c' ⊞₂ u') = aux_sym_10020.aux_sym_6129 (ζ E c) (ζ E c') + aux_sym_10020.aux_sym_6129 u u' :=
    fun c c' u u' hu hu' => eq_of_nnreal_lem_95 h hE hi hu hu' c c'
  have hz := aux_eq_zero_lem_1105 h hE
  have e₁ : aux_sym_10020.aux_sym_6129 (ζ E a ⊞₂ y) (ζ E b) = aux_sym_10020.aux_sym_6129 (ζ E a) (ζ E b) := by
    simpa [aux_sym_10020.aux_sym_4274, aux_sym_10020.aux_eq_zero_lem_235] using aux_sym_4052 a b y 0 hy h0
  have e₂ : aux_sym_10020.aux_sym_6129 (ζ E (a + b)) (ζ E a ⊞₂ y) = aux_sym_10020.aux_sym_6129 (ζ E (a + b)) (ζ E a) := by
    simpa [aux_sym_10020.aux_sym_4274, aux_sym_10020.aux_eq_zero_lem_1076] using aux_sym_4052 (a + b) a 0 y h0 hy
  have e₃ : aux_sym_10020.aux_sym_6129 y (ζ E a ⊞₂ y) = aux_sym_10020.aux_sym_2804 y ^ 2 := by
    simpa [hz, aux_sym_10020.aux_sym_7494 0 y, aux_sym_10020.aux_sym_4274, aux_sym_10020.aux_eq_zero_lem_1076, aux_sym_10020.aux_sym_2604]
      using aux_sym_4052 0 a y y hy hy
  have e₄ : aux_sym_10020.aux_sym_6129 y (ζ E b) = 0 := by
    simpa [hz, aux_sym_10020.aux_sym_7494 0 y, aux_sym_10020.aux_sym_4274, aux_sym_10020.aux_eq_zero_lem_1076, aux_sym_10020.aux_eq_zero_lem_235]
      using aux_sym_4052 0 b y 0 hy h0
  have hab := aux_eq_lem_6757 h hE (a + b) a b
  have hsq : aux_sym_10020.aux_sym_2804 (ζ E (a + b)) ^ 2 = aux_sym_10020.aux_sym_2804 (ζ E a) ^ 2 + aux_sym_10020.aux_sym_2804 (ζ E b) ^ 2 +
      2 * aux_sym_10020.aux_sym_6129 (ζ E a) (ζ E b) := by
    rw [← aux_sym_10020.aux_sym_2604, ← aux_sym_10020.aux_sym_2604, ← aux_sym_10020.aux_sym_2604, aux_eq_lem_6757 h hE, aux_sym_10020.aux_sym_876 (ζ E (a + b)),
      aux_sym_10020.aux_sym_876 (ζ E (a + b)), aux_eq_lem_6757 h hE, aux_eq_lem_6757 h hE, aux_sym_10020.aux_sym_876 (ζ E b) (ζ E a)]
    ring
  have hw : aux_sym_10020.aux_sym_2804 (ζ E a ⊞₂ y ⊞₂ ζ E b) ^ 2 = aux_sym_10020.aux_sym_2804 (ζ E (a + b) ⊞₂ y) ^ 2 := by
    rw [aux_sym_10020.aux_eq_lem_15214, eq_of_nnreal_lem_345 h hE hi hy, eq_of_nnreal_lem_345 h hE hi hy, e₁, hsq]
    ring
  apply aux_sym_10020.aux_eq_lem_16131
  · exact ((pow_left_inj₀ (aux_sym_10020.aux_sym_6881 _) (aux_sym_10020.aux_sym_6881 _) two_ne_zero).1 hw).le
  · rw [eq_of_nnreal_lem_345 h hE hi hy]
    have i₁ := aux_sym_10020.aux_lem_27896 (ζ E (a + b)) (ζ E a ⊞₂ y) (ζ E b)
    have i₂ := aux_sym_10020.aux_lem_27896 y (ζ E a ⊞₂ y) (ζ E b)
    rw [aux_sym_10020.aux_sym_876 (ζ E a ⊞₂ y ⊞₂ ζ E b), aux_sym_10020.aux_sym_876 (ζ E a ⊞₂ y ⊞₂ ζ E b)]
    rw [e₂, e₃, e₄, aux_sym_10020.aux_sym_2604] at *
    linarith
end Family

section One
variable {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E)
include hE
theorem aux_eq_lem_14774 : aux_sym_10020.aux_sym_2804 (zeta ζ E) ^ 2 = n * κ := by
  rw [← aux_sym_10020.aux_sym_2604, show zeta ζ E = ζ (fun _ : Unit => E) (aux_sym_1114 n 1) from rfl,
    sum_eq_of_nnreal_lem_21 h (aux_lem_29076 hE)]
  simp
theorem aux_eq_lem_4966 : aux_sym_10020.aux_sym_2804 (zeta ζ E) = √(n * κ) := by
  rw [← aux_eq_lem_14774 h hE, Real.sqrt_sq (aux_sym_10020.aux_sym_6881 _)]
theorem aux_eq_lem_7483 (g : aux_sym_4202) : g • zeta ζ E = zeta ζ (aux_decl_574 g E) := h.aux_sym_2144 (fun _ : Unit => E) _ g (aux_lem_29076 hE)
theorem aux_lem_6944 {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : auxDef_10189 E Z) : aux_sym_10166 W Z (zeta ζ E) := by
  refine ⟨h.aux_sym_778 (fun _ : Unit => E) _ (aux_lem_29076 hE), fun g hg => ?_⟩
  rw [aux_eq_lem_7483 h hE]
  congr 1
  funext ω
  exact aux_sym_5944 _ _ (congrFun hg ω)
theorem eq_of_zmod_lem_322 {Δ : Type} {Z : aux_sym_1797 → Δ} (hi : Indep E Z) (f : Δ → ZMod (p ^ n)) :
    zeta ζ (fun ω => E ω + f (Z ω)) ⊞₂ aux_sym_5829 W l Z = zeta ζ E ⊞₂ aux_sym_5829 W l Z := h.zmod_fld_5 E Z f _ hE hi sum_le_lem_17
theorem dist_le_of_zmod_lem_13 {E' : aux_sym_1797 → ZMod (p ^ n)} (h_step_42058 : AuxNs2909 E') :
    dist (zeta ζ E) (zeta ζ E') ≤ 4 * l * √(H fun ω => E ω - E' ω) := by
  refine (h.mod E E' _ hE h_step_42058).trans ?_
  gcongr
  calc _ ≤ (l : ℝ) * 1 := by
        gcongr
        exact_mod_cast sum_le_lem_17
    _ = l := mul_one _
theorem eq_of_nnreal_lem_116 {Δ : Type} {Z : aux_sym_1797 → Δ} (hi : Indep E Z) (c : ℝ≥0) :
    aux_sym_10020.aux_sym_6129 (zeta ζ E) (aux_sym_5829 W c (aux_sym_352 E Z)) = c * (n * κ₁) := by
  rw [show aux_sym_5829 W c (aux_sym_352 E Z) = c • aux_sym_5829 W 1 (aux_sym_352 E Z) by simp only [aux_sym_5829, one_smul],
    aux_sym_10020.eq_of_nnreal_lem_359]
  rw [show zeta ζ E = ζ (fun _ : Unit => E) fun q => top n 1 q.2 from rfl, h.zmod_fld_3 E Z _ hE hi,
    aux_eq_lem_3538]
end One

section Two
theorem eq_of_zmod_lem_246 {E : Fin 2 → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω) :
    zeta ζ (E 0) ⊞₂ zeta ζ (E 1) = ζ E (aux_sym_1114 n 1) := by
  have e : (1 : Fin 2 → ℝ≥0) = Pi.single 0 1 + Pi.single 1 1 := by
    funext i
    fin_cases i <;> simp
  rw [e, eq_of_nnreal_lem_228, h.add E _ _ hE, aux_eq_lem_6764 h hE, aux_eq_lem_6764 h hE]
theorem eq_of_zmod_lem_227 {A B : aux_sym_1797 → ZMod (p ^ n)} (hu : AuxNs2909 (aux_sym_352 A B)) :
    zeta ζ (fun ω => A ω + B ω) ⊞₂ zeta ζ B = zeta ζ A ⊞₂ zeta ζ B := by
  have hAB : AuxNs2909 fun ω α => (![A, B] : Fin 2 → aux_sym_1797 → ZMod (p ^ n)) α ω := aux_lem_21941.2 hu
  have hSB : AuxNs2909 fun ω α => (![fun ω => A ω + B ω, B] : Fin 2 → aux_sym_1797 → ZMod (p ^ n)) α ω :=
    aux_lem_21941.2 (aux_lem_3356 hu)
  have aux_sym_10764 : Function.update ![A, B] 0 (fun ω => 1 * (![A, B] : Fin 2 → aux_sym_1797 → ZMod (p ^ n)) 0 ω +
      1 * (![A, B] : Fin 2 → aux_sym_1797 → ZMod (p ^ n)) 1 ω) = ![fun ω => A ω + B ω, B] := by
    funext i
    fin_cases i <;> simp
  have := h.aux_sym_4519 ![A, B] (aux_sym_1114 n 1) 0 1 1 1 (by decide) isUnit_one hAB fun _ => le_rfl
  rw [aux_sym_10764] at this
  have l₁ := eq_of_zmod_lem_246 h hSB
  have l₂ := eq_of_zmod_lem_246 h hAB
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at l₁ l₂
  rw [l₁, l₂, this]
end Two

end aux_sym_4249.AuxNs1028.AuxNs1232
