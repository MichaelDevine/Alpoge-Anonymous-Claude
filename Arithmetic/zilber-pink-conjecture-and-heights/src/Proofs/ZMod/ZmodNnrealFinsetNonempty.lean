module

public import Proofs.Matrix.MatrixCoprimeTendstoLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.AuxNs4096
open AuxNs1028

theorem aux_sym_4285 : aux_sym_62.Nonempty := ⟨0, by simp [aux_sym_62]⟩

theorem aux_lem_1699 {A : Type} [IntCast A] {q : AuxNs4792 (aux_sym_3628 A) → Prop}
    (hq : ∀ x : AuxNs4792 (aux_sym_3628 ℤ), x.AuxNs149 → q (x.map fun z l => (z l : A)))
    {x : aux_sym_7815 (AuxNs4792 (aux_sym_3628 ℤ))} (hx : x.AuxNs366 AuxNs4792.AuxNs149) : (up A x).AuxNs366 q := by
  induction x with
  | atom y => exact hq y hx
  | sup _ _ ihx ihy | inf _ _ ihx ihy => exact ⟨ihx hx.1, ihy hx.2⟩

namespace aux_sym_584
variable {k : aux_sym_584}

theorem AuxNs2103.aux_sym_3445 (hk : k.AuxNs2103) (l : Fin 7) : 0 < k.τ l := by
  fin_cases l <;> simp [aux_sym_584.τ, hk.aux_sym_2856.1, one_half_pos.trans hk.aux_sym_7745.1]

theorem AuxNs2103.aux_lt_lem_974 (hk : k.AuxNs2103) : 0 < k.g₂ := hk.γ₂.1.trans_lt hk.γ₂.2

theorem aux_lem_21817 {V : Type} {θ : ℝ} (hθ : 0 ≤ θ) : (AuxNs4792.c aux_sym_7367 θ : AuxNs4792 V).AuxNs149 := by
  refine ⟨fun l => ?_, ⟨6, by norm_num [aux_sym_7367]⟩, hθ⟩
  fin_cases l <;> simp [aux_sym_7367]

theorem AuxNs2103.aux_lem_18579 (hk : k.AuxNs2103) {V : Type} : (k.h : aux_sym_7815 (AuxNs4792 V)).AuxNs366 AuxNs4792.AuxNs149 :=
  aux_lem_21817 hk.θ.le

theorem aux_lem_24271 {γ : ℝ} (hγ : 0 ≤ γ) : (o γ).AuxNs366 AuxNs4792.AuxNs149 :=
  ⟨Finset.singleton_nonempty 6, hγ⟩

theorem AuxNs2103.aux_sym_2448 (hk : k.AuxNs2103) (v : Fin 3) (e : ℕ) : (k.a v e).AuxNs366 AuxNs4792.AuxNs149 := by
  have h5 : 0 ≤ 5 * k.θ := by linarith [hk.θ]
  simp only [aux_sym_584.a, aux_sym_7815.aux_lem_4021, List.mem_map]
  exact ⟨⟨aux_sym_4285, h5⟩, by rintro _ ⟨z, -, rfl⟩; exact ⟨aux_sym_4285, h5⟩⟩

theorem AuxNs2103.aux_lem_31811 (hk : k.AuxNs2103) (v : Fin 3) : (k.d v).AuxNs366 AuxNs4792.AuxNs149 := by
  have h3 : 0 ≤ 3 * k.θ := by linarith [hk.θ]
  simp only [aux_sym_584.d, aux_sym_7815.aux_lem_4021, List.mem_map]
  exact ⟨⟨Finset.univ_nonempty, h3⟩,
    by rintro _ ⟨z, -, rfl⟩; exact ⟨Finset.univ_nonempty, h3⟩⟩

theorem aux_lt_lem_616 {q : Fin 3 × ℕ} (hq : q ∈ k.types) : 0 < k.g q.2 :=
  (Finset.mem_filter.1 hq).2

theorem aux_mem_lem_516 {v : Fin 3} {e : ℕ} (he : 1 ≤ e ∧ e ≤ k.r₀ ^ 2) (hg : 0 < k.g e) :
    (v, e) ∈ k.types :=
  Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_Icc.2 he⟩, hg⟩

theorem AuxNs2103.aux_lem_18721 (hk : k.AuxNs2103) : k.k₁.AuxNs366 AuxNs4792.AuxNs149 := by
  rw [aux_sym_584.k₁, aux_sym_7815.aux_lem_4021]
  refine ⟨⟨hk.aux_lem_18579, fun l => ?_, ⟨1, ?_⟩, hk.γ₁⟩, ?_⟩
  · fin_cases l <;> simp [w₁, hk.aux_sym_2856.2, hk.aux_sym_7745.2]
  · simpa [w₁] using hk.aux_sym_7745.1.le
  · simp only [List.mem_map, Finset.mem_toList]
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨hk.aux_sym_2448 _ _, aux_lem_24271 (by linarith [aux_lt_lem_616 hq, hk.θ])⟩

theorem AuxNs2103.aux_lem_14990 (hk : k.AuxNs2103) : k.k₂.AuxNs366 AuxNs4792.AuxNs149 := by
  rw [aux_sym_584.k₂, aux_sym_7815.aux_lem_4021]
  refine ⟨⟨hk.aux_lem_18579, fun l => ?_, ⟨1, ?_⟩, hk.γ₂.1⟩, ?_⟩
  · fin_cases l <;> simp [w₂, hk.aux_sym_2856.2, hk.aux_sym_7745.2]
  · simpa [w₂] using hk.aux_sym_7745.1.le
  · simp only [List.mem_map]
    rintro _ ⟨v, -, rfl⟩
    exact ⟨⟨hk.aux_lem_18721, hk.aux_lem_31811 v⟩, aux_lem_24271 (by linarith [hk.aux_lt_lem_974, hk.θ])⟩

theorem AuxNs2103.aux_lem_1158 (hk : k.AuxNs2103) (R : AuxNs6363) {x : aux_sym_7815 (AuxNs4792 (aux_sym_3628 ℤ))}
    (hx : x.AuxNs366 AuxNs4792.AuxNs149) : (up auxDef_283 x).AuxNs366 fun y => y.AuxNs149 ∧ y.aux_sym_7570 R k.τ := by
  refine aux_lem_1699 (fun y hy => ?_) hx
  cases y <;> exact ⟨hy, by first | exact of_nnreal_lem_374 R hk.aux_sym_3445 _ | trivial⟩

end aux_sym_584

section Points
variable (a b u u' : ℕ → ℕ) {l : Fin 7}

theorem aux_eq_lem_7611 (h4 : (l : ℕ) < 4) : z₁ a b l = aux_sym_8275 a b u u' l := by
  fin_cases l <;> simp_all [z₁, aux_sym_8275]

theorem aux_eq_lem_14940 (h4 : (l : ℕ) < 4) : z₂ a b l = aux_sym_529 a b u l := by
  fin_cases l <;> simp_all [z₂, aux_sym_529]

theorem aux_eq_lem_15360 (hl : l ∈ aux_sym_62) (h4 : (l : ℕ) < 4) : aux_sym_529 a b u l = z₁ a b l := by
  fin_cases l <;> simp_all [aux_sym_62, aux_sym_529, z₁]

end Points

theorem zmod_eq_lem_240 (i m : ℕ) (x : aux_sym_7815 (AuxNs4792 (aux_sym_3628 ℤ))) :
    (up auxDef_283 x).map (AuxNs4792.map (aux_sym_81 i m)) = up (ZMod m) x := by
  induction x with
  | atom y => cases y <;> rfl
  | sup x y hx hy => exact congrArg₂ aux_sym_7815.sup hx hy
  | inf x y hx hy => exact congrArg₂ aux_sym_7815.inf hx hy

section AuxNs1836
variable (i m : ℕ) (a b : ℕ → ℕ)

theorem zmod_eq_lem_259 : aux_sym_81 i m (z₂ a b) = ![(a i : ZMod m), b i, a i, b i, 0, 0, 0] := by
  funext l; fin_cases l <;> simp [aux_sym_81, z₂]

theorem zmod_eq_lem_155 (u u' : ℕ → ℕ) :
    aux_sym_81 i m (aux_sym_8275 a b u u') = ![(a i : ZMod m), b i, 0, 0, u i, u' i, u i] := by
  funext l; fin_cases l <;> simp [aux_sym_81, aux_sym_8275]

theorem zmod_eq_lem_105 (u : ℕ → ℕ) :
    aux_sym_81 i m (aux_sym_529 a b u) = ![(a i : ZMod m), b i, a i, b i, 0, 0, u i] := by
  funext l; fin_cases l <;> simp [aux_sym_81, aux_sym_529]

variable {a b} {c : ℕ → ℕ}

theorem zmod_eq_lem_58 (hc : a i + b i = c i) {v : Fin 3} {e : ℕ} {u u' : ℕ → ℕ}
    (aux_sym_6589 : ![a, b, c] v i = u i ^ e * u' i) :
    aux_sym_81 i m (aux_sym_8275 a b u u') = sig v e ![![(b i : ZMod m), a i, b i] v, u i, u' i] := by
  have hc' : (a i : ZMod m) + b i = c i := by rw [← Nat.cast_add, hc]
  have hv' : ((![a, b, c] v i : ℕ) : ZMod m) = (u i : ZMod m) ^ e * u' i := by
    rw [aux_sym_6589]; push_cast; ring
  rw [zmod_eq_lem_155]
  funext l
  fin_cases v <;> fin_cases l <;> simp [sig] at hv' ⊢ <;>
    first | linear_combination hv' | linear_combination hc' + hv'

theorem zmod_eq_lem_231 (hc : a i + b i = c i) (v : Fin 3) :
    aux_sym_81 i m (aux_sym_529 a b (![a, b, c] v)) = auxDef_9556 v ![(a i : ZMod m), b i] := by
  rw [zmod_eq_lem_105]
  funext l
  fin_cases v <;> fin_cases l <;> simp [auxDef_9556, ← hc]

end AuxNs1836

end aux_sym_4249.AuxNs4096
