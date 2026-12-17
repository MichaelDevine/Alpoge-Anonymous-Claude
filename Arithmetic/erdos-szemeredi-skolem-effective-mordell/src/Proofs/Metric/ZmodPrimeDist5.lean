module

public import Proofs.Measure.MeasureZmodLog
import Proofs.Measure.MeasureSubgroupFilter4

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs1232
open aux_sym_10020 aux_sym_1256

section Weights
variable {n : ℕ} {σ : Type}
def aux_sym_1114 (n : ℕ) (t : σ → ℝ≥0) : σ × Fin n → ℝ≥0 := fun q => top n (t q.1) q.2

theorem eq_of_nnreal_lem_224 (t : ℝ≥0) (j : Fin (n + 1)) : top (n + 1) t j = if j = Fin.last n then t else 0 := by
  simp [top, Fin.ext_iff]
theorem eq_of_nnreal_lem_228 (s t : σ → ℝ≥0) : aux_sym_1114 n (s + t) = aux_sym_1114 n s + aux_sym_1114 n t := by
  funext q
  simp only [aux_sym_1114, top, Pi.add_apply]
  split_ifs <;> simp
theorem sum_le_lem_17 : ∑ j, top n 1 j ≤ 1 := by
  cases n <;> simp [eq_of_nnreal_lem_224]
theorem aux_eq_lem_3538 (κ : ℝ) : aux_sym_127 n κ (top n 1) = n * κ := by
  cases n <;> simp [aux_sym_127, eq_of_nnreal_lem_224, apply_ite NNReal.toReal]
theorem sum_eq_of_nnreal_lem_14 [Fintype σ] [DecidableEq σ] (κ : ℝ) (s t : σ → ℝ≥0) :
    ∑ x, ∑ y, (aux_sym_1114 n s x : ℝ) * aux_decl_156 σ n κ x y * aux_sym_1114 n t y = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Fintype.sum_prod_type, aux_sym_1114, eq_of_nnreal_lem_224, apply_ite NNReal.toReal, aux_decl_156, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp
    ring
end Weights

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def zeta (ζ : AuxNs5297 W n) (E : aux_sym_1797 → ZMod (p ^ n)) : W.M.F := ζ (fun _ : Unit => E) fun q => top n 1 q.2

omit [NeZero p] in
theorem of_nnreal_lem_334 (c : ℝ≥0) {Δ : Type} {Z : aux_sym_1797 → Δ} (h : Loc Z) : aux_sym_10166 W Z (aux_sym_5829 W c Z) :=
  ⟨(aux_lem_27251 _).aux_sym_10291 c fun t => aux_sym_3844.aux_mem_lem_2453 (.gen ⟨_, t, aux_lem_15041 h, rfl⟩),
    fun g hg => by rw [aux_eq_lem_14205 W g c h, hg]⟩
omit [NeZero p] in
theorem aux_lem_2502 {Δ : Type} (Z : aux_sym_1797 → Δ) : aux_sym_10166 W Z 0 := ⟨(aux_lem_27251 _).aux_sym_8603, fun g _ => aux_sym_9332 g⟩

variable (h : ZmodDistNnrealStruct ζ κ κ₁ l)
include h

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω)
include hE
theorem aux_eq_zero_lem_1105 : ζ E 0 = 0 := by
  rw [← aux_sym_10020.nnreal_eq_zero_lem_2 (ζ E 0), ← h.smul E 0 0 hE, _root_.smul_zero]
theorem sum_eq_of_nnreal_lem_21 (s t : σ → ℝ≥0) :
    aux_sym_10020.aux_sym_6129 (ζ E (aux_sym_1114 n s)) (ζ E (aux_sym_1114 n t)) = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  rw [h.gram E _ _ hE, sum_eq_of_nnreal_lem_14]
theorem aux_eq_lem_6757 (a b c : σ × Fin n → ℝ≥0) :
    aux_sym_10020.aux_sym_6129 (ζ E a) (ζ E (b + c)) = aux_sym_10020.aux_sym_6129 (ζ E a) (ζ E b) + aux_sym_10020.aux_sym_6129 (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
theorem aux_eq_lem_6764 (α : σ) : ζ E (aux_sym_1114 n (Pi.single α 1)) = zeta ζ (E α) := by
  rw [h.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ hE fun q hq => ?_]
  · exact congrArg (ζ _) (funext fun q => congrArg (top n · q.2) (Pi.single_eq_same α 1))
  · have : q.1 ≠ α := fun e => hq ⟨(), e.symm⟩
    simp [aux_sym_1114, top, this]

variable {Δ : Type} {Z : aux_sym_1797 → Δ} (hi : Indep (fun ω α => E α ω) Z) {y y' : W.M.F}
include hi
theorem eq_of_nnreal_lem_95 (hy : aux_sym_10166 W Z y) (hy' : aux_sym_10166 W Z y') (a b : σ × Fin n → ℝ≥0) :
    aux_sym_10020.aux_sym_6129 (ζ E a ⊞₂ y) (ζ E b ⊞₂ y') = aux_sym_10020.aux_sym_6129 (ζ E a) (ζ E b) + aux_sym_10020.aux_sym_6129 y y' := by
  have norm : ∀ a {y}, aux_sym_10166 W Z y → aux_sym_10020.aux_sym_2804 (ζ E a ⊞₂ y) ^ 2 = aux_sym_10020.aux_sym_2804 (ζ E a) ^ 2 + aux_sym_10020.aux_sym_2804 y ^ 2 := by
    intro a y hy
    have := h.prod E Z a 0 y 0 hE hi hy (aux_lem_2502 Z)
    rwa [aux_eq_zero_lem_1105 h hE, aux_sym_4274] at this
  rw [aux_sym_10020.aux_sym_6129, aux_sym_10020.aux_sym_6129, aux_sym_10020.aux_sym_6129, norm a hy, norm b hy', h.prod E Z a b y y' hE hi hy hy']
  ring
theorem eq_of_nnreal_lem_43 (hy : aux_sym_10166 W Z y) (a b : σ × Fin n → ℝ≥0) : ζ E a ⊞₂ y ⊞₂ ζ E b = ζ E (a + b) ⊞₂ y := by
  have left := fun a => eq_of_nnreal_lem_95 h hE hi hy hy a
  have right := fun a b => eq_of_nnreal_lem_95 h hE hi hy (aux_lem_2502 Z) a b
  simp only [aux_sym_4274, aux_eq_zero_lem_235, add_zero] at right
  have add := aux_eq_lem_6757 h hE (a + b) a b
  have sq : aux_sym_10020.aux_sym_2804 (ζ E a ⊞₂ y ⊞₂ ζ E b) ^ 2 = aux_sym_10020.aux_sym_2804 (ζ E (a + b) ⊞₂ y) ^ 2 := by
    rw [aux_eq_lem_15214, ← aux_sym_2604, ← aux_sym_2604 (_ ⊞₂ y), left, left, right, aux_sym_2604 (ζ E (a + b)), h.add E a b hE,
      aux_eq_lem_15214, aux_sym_2604]
    ring
  refine (aux_eq_lem_16131 ((sq_le_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1 sq.ge) (le_of_eq ?_)).symm
  rw [sq, ← aux_sym_2604, left, left, right, add]
  ring
end Family

section One
variable {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E)
include hE
theorem aux_eq_lem_14774 : aux_sym_10020.aux_sym_2804 (zeta ζ E) ^ 2 = n * κ := by
  simpa [aux_sym_2604] using! sum_eq_of_nnreal_lem_21 h (E := fun _ : Unit => E) (aux_lem_29076 hE) 1 1
theorem aux_eq_lem_4966 : aux_sym_10020.aux_sym_2804 (zeta ζ E) = √(n * κ) := by
  rw [← aux_eq_lem_14774 h hE, Real.sqrt_sq (aux_sym_6881 _)]
theorem aux_eq_lem_7483 (g : aux_sym_4202) : g • zeta ζ E = zeta ζ (aux_decl_574 g E) := h.aux_sym_2144 _ _ g (aux_lem_29076 hE)
theorem aux_lem_6944 {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : auxDef_10189 E Z) : aux_sym_10166 W Z (zeta ζ E) :=
  ⟨h.aux_sym_778 _ _ (aux_lem_29076 hE), aux_sym_34.mono (fun g hg => by rw [aux_eq_lem_7483 h hE, hg]) aux_sym_5944⟩
theorem eq_of_zmod_lem_322 {Δ : Type} {Z : aux_sym_1797 → Δ} (hi : Indep E Z) (f : Δ → ZMod (p ^ n)) :
    zeta ζ (fun ω => E ω + f (Z ω)) ⊞₂ aux_sym_5829 W l Z = zeta ζ E ⊞₂ aux_sym_5829 W l Z := h.zmod_fld_5 E Z f _ hE hi sum_le_lem_17
theorem dist_le_of_zmod_lem_13 {E' : aux_sym_1797 → ZMod (p ^ n)} (h_step_42058 : AuxNs2909 E') :
    dist (zeta ζ E) (zeta ζ E') ≤ 4 * l * √(H fun ω => E ω - E' ω) := by
  refine (h.mod E E' _ hE h_step_42058).trans ?_
  have : ((∑ j, top n 1 j : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast sum_le_lem_17
  gcongr
  exact mul_le_of_le_one_right l.2 this
theorem eq_of_nnreal_lem_116 {Δ : Type} {Z : aux_sym_1797 → Δ} (hi : Indep E Z) (c : ℝ≥0) :
    aux_sym_10020.aux_sym_6129 (zeta ζ E) (aux_sym_5829 W c (aux_sym_352 E Z)) = c * (n * κ₁) := by
  have := h.zmod_fld_3 E Z (fun q => top n 1 q.2) hE hi
  rw [aux_sym_5829, one_smul, aux_eq_lem_3538] at this
  rw [aux_sym_5829, eq_of_nnreal_lem_359, ← this]
  rfl
end One

section Two
theorem eq_of_zmod_lem_246 {E : Fin 2 → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω) :
    zeta ζ (E 0) ⊞₂ zeta ζ (E 1) = ζ E (aux_sym_1114 n 1) := by
  rw [← aux_eq_lem_6764 h hE, ← aux_eq_lem_6764 h hE, ← h.add E _ _ hE, ← eq_of_nnreal_lem_228]
  congr 2
  funext α
  fin_cases α <;> simp
theorem eq_of_zmod_lem_227 {A B : aux_sym_1797 → ZMod (p ^ n)} (hu : AuxNs2909 (aux_sym_352 A B)) :
    zeta ζ (fun ω => A ω + B ω) ⊞₂ zeta ζ B = zeta ζ A ⊞₂ zeta ζ B := by
  have h₁ : AuxNs2909 fun ω α => ![A, B] α ω := aux_lem_21941.2 hu
  have h₂ : AuxNs2909 fun ω α => ![fun ω => A ω + B ω, B] α ω := aux_lem_21941.2 (aux_lem_3356 hu)
  refine (eq_of_zmod_lem_246 h h₂).trans (Eq.trans ?_ (eq_of_zmod_lem_246 h h₁).symm)
  rw [← h.aux_sym_4519 ![A, B] (aux_sym_1114 n 1) 0 1 1 1 zero_ne_one isUnit_one h₁ fun _ => le_rfl]
  congr 1
  funext α
  fin_cases α <;> simp
end Two

end aux_sym_4249.AuxNs1028.AuxNs1232
