module
public import Proofs.Measure.MeasureZmodFilter28
import Proofs.Matrix.MatrixZmodPrime44
import Proofs.Measure.MeasureFilterDistEq14

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028
open aux_sym_10020 AuxNs1232

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def aux_sym_10578 (ζ : AuxNs5297 W n) (E : Fin 2 → aux_sym_1797 → ZMod (p ^ n)) (v : Fin 3) : W.M.F :=
  ζ (fun _ : Unit => ![E 0, E 0 + E 1, E 1] v) fun q => top n 1 q.2
def aux_decl_421 (ζ : AuxNs5297 W n) (E : Fin 2 → aux_sym_1797 → ZMod (p ^ n)) : W.M.F := ζ E fun q => top n (![2, 1] q.1) q.2

omit [NeZero p] in
private theorem eq_of_zmod_lem_169 (E : Fin 2 → aux_sym_1797 → ZMod (p ^ n)) :
    aux_sym_10578 ζ E = ![zeta ζ (E 0), zeta ζ fun ω => E 0 ω + E 1 ω, zeta ζ (E 1)] := by
  funext v; fin_cases v <;> rfl

omit [NeZero p] in
private theorem eq_of_zmod_lem_351 (E : Fin 2 → aux_sym_1797 → ZMod (p ^ n)) : aux_decl_421 ζ E = ζ E (aux_sym_1114 n ![2, 1]) := rfl

private theorem eq_of_zmod_lem_285 (h : ZmodDistNnrealStruct ζ κ κ₁ l) {E : Fin 2 → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω) :
    aux_decl_421 ζ E = zeta ζ (E 0) ⊞₂ (zeta ζ (E 0) ⊞₂ zeta ζ (E 1)) := by
  have e : (![2, 1] : Fin 2 → ℝ≥0) = Pi.single 0 1 + 1 := by
    funext v; fin_cases v <;> norm_num
  rw [eq_of_zmod_lem_351, e, eq_of_nnreal_lem_228, h.add _ _ _ hE, aux_eq_lem_6764 h hE, eq_of_zmod_lem_246 h hE]

private theorem eq_of_zmod_lem_376 (h : ZmodDistNnrealStruct ζ κ κ₁ l) {E : Fin 2 → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω) :
    aux_sym_10020.aux_sym_2804 (aux_decl_421 ζ E) ^ 2 = 5 * (n * κ) := by
  rw [← aux_sym_10020.aux_sym_2604, eq_of_zmod_lem_351, sum_eq_of_nnreal_lem_21 h hE]
  simp [Fin.sum_univ_two]
  norm_num

theorem of_zmod_lem_226 (h : ZmodDistNnrealStruct ζ κ κ₁ l) {E : Fin 2 → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω) :
    let hP := aux_decl_254 p (aux_sym_5246 _) (aux_sym_10578 ζ E) (0 : AlgebraicClosure (ZMod p))
    dist hP (aux_decl_421 ζ E) ^ 2 ≤ 5 * (n * κ) - aux_sym_10020.aux_sym_2804 hP ^ 2 := by
  intro hP
  have h_step_21913 : aux_sym_1256.AuxNs2909 (aux_sym_1256.aux_sym_352 (E 0) (E 1)) :=
    aux_sym_1256.aux_sym_1069.aux_lem_17925 hE (finTwoArrowEquiv _)
  have three := aux_lem_19279 W.mass p (zeta ζ (E 0)) (zeta ζ fun ω => E 0 ω + E 1 ω) (zeta ζ (E 1))
  simp only at three
  rw [eq_of_zmod_lem_227 h h_step_21913, ← eq_of_zmod_lem_169] at three
  have sup := aux_lem_27896 hP (zeta ζ (E 0)) (zeta ζ (E 0) ⊞₂ zeta ζ (E 1))
  rw [← eq_of_zmod_lem_285 h hE] at sup
  have le : aux_sym_10020.aux_sym_2804 hP ^ 2 ≤ aux_sym_10020.aux_sym_6129 hP (aux_decl_421 ζ E) := by
    rw [aux_sym_10020.aux_sym_876 hP, aux_sym_10020.aux_sym_876 hP] at sup
    exact three.trans sup
  rw [aux_sym_10020.dist_lem, eq_of_zmod_lem_376 h hE]
  linarith

private def auxDef_11903 (q l₁ l₂ : ℕ) : Fin 3 → aux_sym_1797 → ℕ := ![aux_sym_5312 q l₁, fun ω => aux_sym_5312 q l₁ ω + aux_sym_5312 q l₂ ω, aux_sym_5312 q l₂]

private theorem aux_lem_23442 {q l₁ l₂ : ℕ} (v : Fin 3) :
    aux_sym_1256.auxDef_10189 (auxDef_11903 q l₁ l₂ v) (aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  fin_cases v <;> simp [auxDef_11903, e₁, e₂]

private theorem aux_lem_6062 (q l₁ l₂ : ℕ) : aux_sym_1256.Loc (aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂)) := ⟨_, aux_lem_1273⟩

omit [NeZero p] in
private theorem aux_eq_lem_5594 {q l₁ l₂ : ℕ} :
    nnrealDef_88 W l q l₁ l₂ = aux_sym_5829 W (3 / 2 * l) (aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂)) := rfl

private def shift (E : Fin 2 → aux_sym_1797 → ZMod (p ^ n)) (q l₁ l₂ : ℕ) (α : Fin 2) (ω : aux_sym_1797) : ZMod (p ^ n) :=
  E α ω + ![(aux_sym_5312 q l₁ ω : ZMod (p ^ n)), aux_sym_5312 q l₂ ω] α

omit [Fact p.Prime] in
private theorem of_zmod_lem_50 {E : Fin 2 → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω) (v : Fin 3) :
    AuxNs2909 (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) ∧
      aux_sym_1256.auxDef_10189 (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) (fun ω α => E α ω) := by
  have u := aux_sym_1256.aux_iff_lem_1763.1 hE
  fin_cases v
  · exact ⟨u.1 0, fun ω ω' e => congrFun e 0⟩
  · exact ⟨(aux_sym_1256.aux_sym_3104.1 (AuxNs1232.aux_lem_3356 (AuxNs1232.aux_lem_21941.1 hE))).1,
      fun ω ω' e => by
        have e₀ : E 0 ω = E 0 ω' := congrFun e 0
        have e₁ : E 1 ω = E 1 ω' := congrFun e 1
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [e₀, e₁]⟩
  · exact ⟨u.1 1, fun ω ω' e => congrFun e 1⟩

omit [Fact p.Prime] in
private theorem aux_lem_19588 {E : Fin 2 → aux_sym_1797 → ZMod (p ^ n)} {q l₁ l₂ : ℕ} (hE : AuxNs2909 fun ω α => E α ω)
    (hi : Indep (fun ω α => E α ω) (aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂))) :
    (AuxNs2909 fun ω α => shift E q l₁ l₂ α ω) ∧
      Indep (fun ω α => shift E q l₁ l₂ α ω) (aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂)) :=
  hi.aux_sym_4519 hE fun z => Equiv.addRight ![(z.1 : ZMod (p ^ n)), z.2]

omit [Fact p.Prime] in
private theorem aux_lem_3381 {E : Fin 2 → aux_sym_1797 → ZMod (p ^ n)} {q l₁ l₂ : ℕ} (hE : AuxNs2909 fun ω α => E α ω)
    (hi : Indep (fun ω α => E α ω) (aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂))) :
    ∃ g : aux_sym_4202, (∀ α, aux_decl_574 g (E α) = shift E q l₁ l₂ α) ∧
      aux_decl_574 g (aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂)) = aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂) := by
  obtain ⟨g, h₁, h₂⟩ := aux_sym_1256.aux_lem_23983 hE hi fun z => Equiv.addRight ![(z.1 : ZMod (p ^ n)), z.2]
  exact ⟨g, fun α => funext fun ω => congrFun (congrFun h₁ ω) α, h₂⟩

private theorem aux_eq_lem_2451 (h : ZmodDistNnrealStruct ζ κ κ₁ l) {E : Fin 2 → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hi : Indep (fun ω α => E α ω) (aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂))) :
    aux_sym_10020.aux_sym_6129 (zeta ζ (E 0)) (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂) = 2 * (n * κ) := by
  have e := eq_of_nnreal_lem_95 h hE hi (aux_lem_2502 _) (of_nnreal_lem_334 (3 / 2 * l) (aux_lem_6062 q l₁ l₂))
    (aux_sym_1114 n (Pi.single 0 1)) (aux_sym_1114 n ![2, 1])
  rw [aux_sym_10020.aux_sym_4274, aux_sym_10020.aux_eq_zero_lem_1076, add_zero, sum_eq_of_nnreal_lem_21 h hE, aux_eq_lem_6764 h hE] at e
  rw [aux_eq_lem_5594,
    eq_of_zmod_lem_351 (ζ := ζ) E, e]
  simp [Fin.sum_univ_two]

private theorem le_of_zmod_nnreal_lem_22 (h : ZmodDistNnrealStruct ζ κ κ₁ l) {E : Fin 2 → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω)
    {Δ : Type} {A : aux_sym_1797 → ZMod (p ^ n)} {Z : aux_sym_1797 → Δ} (hA : AuxNs2909 A) (h_step_7981 : Indep A Z)
    (hi : Indep (fun ω α => E α ω) (aux_sym_1256.aux_sym_352 A Z)) (c : ℝ≥0) :
    aux_sym_10020.aux_sym_6129 (zeta ζ fun ω => A ω + E 0 ω) (aux_decl_421 ζ E ⊞₂ aux_sym_5829 W c (aux_sym_1256.aux_sym_352 A Z)) ≤ c * (n * κ₁) := by
  have u0 : AuxNs2909 (E 0) := (aux_sym_1256.aux_iff_lem_1763.1 hE).1 0
  have i0 : Indep A (E 0) := (hi.mono (fun ω ω' e => congrFun e 0) (aux_sym_1256.aux_sym_1069.aux_sym_10186 A Z)).symm
  have aux_sym_4519 := eq_of_zmod_lem_227 h (aux_sym_1256.aux_sym_3104.2 ⟨hA, u0, i0⟩)
  have h_step_28630 : aux_sym_1256.Loc (aux_sym_1256.aux_sym_352 A Z) := hA.1.aux_sym_352 h_step_7981.2.1
  have aux_sym_5055 := aux_lem_6944 h hA (aux_sym_1256.aux_sym_1069.aux_sym_10186 A Z)
  have fL := of_nnreal_lem_334 (W := W) c h_step_28630
  have both := eq_of_nnreal_lem_95 h hE hi aux_sym_5055 fL (aux_sym_1114 n (Pi.single 0 1)) (aux_sym_1114 n ![2, 1])
  have one := eq_of_nnreal_lem_95 h hE hi (aux_lem_2502 _) fL (aux_sym_1114 n (Pi.single 0 1)) (aux_sym_1114 n ![2, 1])
  rw [aux_eq_lem_6764 h hE, ← eq_of_zmod_lem_351 (ζ := ζ) E, eq_of_nnreal_lem_116 h hA h_step_7981] at both
  rw [aux_eq_lem_6764 h hE, ← eq_of_zmod_lem_351 (ζ := ζ) E, aux_sym_10020.aux_sym_4274, aux_sym_10020.aux_eq_zero_lem_1076, add_zero] at one
  have sup := aux_sym_10020.aux_lem_27896 (aux_decl_421 ζ E ⊞₂ aux_sym_5829 W c (aux_sym_1256.aux_sym_352 A Z)) (zeta ζ fun ω => A ω + E 0 ω) (zeta ζ (E 0))
  rw [aux_sym_4519, aux_sym_10020.aux_sym_7494 (zeta ζ A), aux_sym_10020.aux_sym_876 _ (zeta ζ (E 0) ⊞₂ _), both,
    aux_sym_10020.aux_sym_876 _ (zeta ζ (E 0)), one, aux_sym_10020.aux_sym_876] at sup
  linarith

omit [NeZero p] in
private theorem dist_log_le_lem_43 {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (z : Fin 3 → W.M.F) :
    ∑ v, dist (z v ⊞₂ aux_sym_5829 W l (auxDef_11903 q l₁ l₂ v)) (z v ⊞₂ aux_decl_311 W l q l₁ l₂ v) ≤ l * √(Real.log 2) := by
  have aux_sym_805 : ∀ v, dist (z v ⊞₂ aux_sym_5829 W l (auxDef_11903 q l₁ l₂ v)) (z v ⊞₂ aux_decl_311 W l q l₁ l₂ v) ≤
      dist (aux_sym_5829 W l (auxDef_11903 q l₁ l₂ v)) (aux_sym_5829 W l (auxDef_12153 q l₁ l₂ v)) := fun v => by
    rw [aux_lem_31703]
    simpa using aux_sym_10020.dist_lem_19 (z v) (aux_sym_5829 W l (auxDef_11903 q l₁ l₂ v)) (z v) (aux_sym_5829 W l (auxDef_12153 q l₁ l₂ v))
  have h_step_51602 : aux_sym_1256.Loc (fun ω => aux_sym_5312 q l₁ ω + aux_sym_5312 q l₂ ω) := (aux_lem_6062 q l₁ l₂).aux_decl_1006 (aux_lem_23442 1)
  have h_step_5207 : aux_sym_1256.Loc fun ω => (aux_sym_5312 q l₁ ω + aux_sym_5312 q l₂ ω) % q := h_step_51602.comp (· % q)
  have h_step_16059 : aux_sym_1256.H (aux_sym_1256.aux_sym_352 (fun ω => aux_sym_5312 q l₁ ω + aux_sym_5312 q l₂ ω) fun ω => (aux_sym_5312 q l₁ ω + aux_sym_5312 q l₂ ω) % q) =
      aux_sym_1256.H (fun ω => aux_sym_5312 q l₁ ω + aux_sym_5312 q l₂ ω) :=
    le_antisymm (aux_sym_1256.aux_le_lem_9674 h_step_51602 fun _ _ e => by simp only [aux_sym_1256.aux_sym_352, e])
      (aux_sym_1256.aux_le_lem_9674 (h_step_51602.aux_sym_352 h_step_5207) (aux_sym_1256.aux_sym_1069.aux_sym_10186 _ _))
  have carry := AuxNs1232.log_le_lem_408 h_step_51602 (q := q) fun ω => by
    have := AuxNs1232.aux_lt_lem_379 hq l₁ ω; have := AuxNs1232.aux_lt_lem_379 hq l₂ ω; omega
  have mid : dist (aux_sym_5829 W l fun ω => aux_sym_5312 q l₁ ω + aux_sym_5312 q l₂ ω) (aux_sym_5829 W l fun ω => (aux_sym_5312 q l₁ ω + aux_sym_5312 q l₂ ω) % q) ≤
      l * √(Real.log 2) := by
    refine (dist_le_lem_40 W l h_step_51602 h_step_5207).trans ?_
    rw [h_step_16059, sub_self, Real.sqrt_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt carry) l.2
  rw [Fin.sum_univ_three]
  have e0 := aux_sym_805 0
  have e1 := aux_sym_805 1
  have e2 := aux_sym_805 2
  simp only [auxDef_11903, auxDef_12153, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, dist_self] at e0 e1 e2 ⊢
  linarith [e1.trans mid]

private theorem aux_eq_lem_7537 (h : ZmodDistNnrealStruct ζ κ κ₁ l) {E : Fin 2 → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hi : Indep (fun ω α => E α ω) (aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂))) {g : aux_sym_4202}
    (hg : ∀ α, aux_decl_574 g (E α) = shift E q l₁ l₂ α)
    (hW : aux_decl_574 g (aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂)) = aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂)) (v : Fin 3) :
    g • (aux_sym_10578 ζ E v ⊞₂ aux_sym_5829 W l (auxDef_11903 q l₁ l₂ v)) = aux_sym_10578 ζ E v ⊞₂ aux_sym_5829 W l (auxDef_11903 q l₁ l₂ v) := by
  obtain ⟨hu, hf⟩ := of_zmod_lem_50 hE v
  have aux_sym_764 : aux_decl_574 g (auxDef_11903 q l₁ l₂ v) = auxDef_11903 q l₁ l₂ v := funext fun ω =>
    aux_lem_23442 v _ _ (congrFun hW ω)
  have h_step_51602 := (aux_lem_6062 q l₁ l₂).aux_decl_1006 (aux_lem_23442 (q := q) (l₁ := l₁) (l₂ := l₂) v)
  have ind : Indep (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) (auxDef_11903 q l₁ l₂ v) := hi.mono hf (aux_lem_23442 v)
  have aux_sym_864 : aux_decl_574 g (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) =
      fun ω => ![E 0, fun ω => E 0 ω + E 1 ω, E 1] v ω + (auxDef_11903 q l₁ l₂ v ω : ZMod (p ^ n)) := by
    have h0 := hg 0
    have h1 := hg 1
    funext ω
    have a0 := congrFun h0 ω
    have a1 := congrFun h1 ω
    simp only [aux_decl_574, Function.comp_apply, shift] at a0 a1
    fin_cases v <;> simp [auxDef_11903, a0, a1]
    ring
  have aux_sym_529 : ![zeta ζ (E 0), zeta ζ fun ω => E 0 ω + E 1 ω, zeta ζ (E 1)] v =
      zeta ζ (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) := by fin_cases v <;> rfl
  rw [aux_sym_1256.aux_sym_5795, eq_of_zmod_lem_169, aux_eq_lem_14205 W g l h_step_51602, aux_sym_764, aux_sym_529, aux_eq_lem_7483 h hu g, aux_sym_864]
  exact eq_of_zmod_lem_322 h hu ind fun s : ℕ => (s : ZMod (p ^ n))

private theorem dist_log_le_of_zmod_lem_3 (h : ZmodDistNnrealStruct ζ κ κ₁ l) {E : Fin 2 → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hi : Indep (fun ω α => E α ω) (aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂))) {δ : ℝ}
    (hδ : dist (aux_decl_254 p (aux_sym_5246 _) (fun v => aux_sym_10578 ζ E v ⊞₂ aux_decl_311 W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂) ≤ δ) :
    dist (aux_decl_421 ζ (shift E q l₁ l₂) ⊞₂ nnrealDef_88 W l q l₁ l₂) (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂) ≤
      2 * δ + 2 * l * √(Real.log 2) := by
  obtain ⟨g, hg, hW⟩ := aux_lem_3381 hE hi
  have aux_sym_3679 : dist (aux_decl_254 p (aux_sym_5246 _) (fun v => aux_sym_10578 ζ E v ⊞₂ aux_sym_5829 W l (auxDef_11903 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))
      (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂) ≤ δ + l * √(Real.log 2) := by
    have aux_sym_10973 := (dist_sum_le_lem_23 W.mass p aux_injective_lem_281 (fun v => aux_sym_10578 ζ E v ⊞₂ aux_sym_5829 W l (auxDef_11903 q l₁ l₂ v))
      (fun v => aux_sym_10578 ζ E v ⊞₂ aux_decl_311 W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p))).1.trans
      (dist_log_le_lem_43 hq (aux_sym_10578 ζ E))
    linarith [dist_triangle
      (aux_decl_254 p (aux_sym_5246 _) (fun v => aux_sym_10578 ζ E v ⊞₂ aux_sym_5829 W l (auxDef_11903 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))
      (aux_decl_254 p (aux_sym_5246 _) (fun v => aux_sym_10578 ζ E v ⊞₂ aux_decl_311 W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂)]
  have h_step_54555 : g • aux_decl_254 p (aux_sym_5246 _) (fun v => aux_sym_10578 ζ E v ⊞₂ aux_sym_5829 W l (auxDef_11903 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)) =
      aux_decl_254 p (aux_sym_5246 _) (fun v => aux_sym_10578 ζ E v ⊞₂ aux_sym_5829 W l (auxDef_11903 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)) := by
    rw [aux_eq_lem_9876 p W g aux_injective_lem_281]
    congr 1
    funext v
    exact aux_eq_lem_7537 h hE hi hg hW v
  have h_step_1636 : g • (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂) = aux_decl_421 ζ (shift E q l₁ l₂) ⊞₂ nnrealDef_88 W l q l₁ l₂ := by
    rw [aux_sym_1256.aux_sym_5795, eq_of_zmod_lem_351 (ζ := ζ) E, h.aux_sym_2144 E _ g hE,
      show (fun α => aux_decl_574 g (E α)) = shift E q l₁ l₂ from funext hg,
      ← eq_of_zmod_lem_351 (ζ := ζ) (shift E q l₁ l₂), aux_eq_lem_5594,
      aux_eq_lem_14205 W g _ (aux_lem_6062 q l₁ l₂), hW]
  rw [← h_step_1636]
  have aux_sym_9805 := dist_triangle (g • (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂))
    (g • aux_decl_254 p (aux_sym_5246 _) (fun v => aux_sym_10578 ζ E v ⊞₂ aux_sym_5829 W l (auxDef_11903 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))
    (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂)
  rw [_root_.dist_smul, h_step_54555] at aux_sym_9805
  linarith [dist_comm (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂)
    (aux_decl_254 p (aux_sym_5246 _) (fun v => aux_sym_10578 ζ E v ⊞₂ aux_sym_5829 W l (auxDef_11903 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))]

private theorem aux_le_lem_7473 {Z : aux_sym_1797 → ℕ × ℕ} {q : ℕ} (h : ∀ ω, (Z ω).1 < q ∧ (Z ω).2 < q) :
    (Set.range Z).ncard ≤ q * q := by
  have sub : Set.range Z ⊆ ((Finset.range q ×ˢ Finset.range q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro _ ⟨ω, rfl⟩
    simp [h ω]
  calc (Set.range Z).ncard ≤ ((Finset.range q ×ˢ Finset.range q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).ncard :=
        Set.ncard_le_ncard sub (Finset.finite_toSet _)
    _ = q * q := by rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_range]

private theorem log_le_lem_80 {π ε a : ℝ} {q : ℕ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε' : ε ≤ 1 / 2) (ha : 0 ≤ a)
    (hab : a ≤ 3 * Real.log q) : Real.binEntropy π + π * a ≤ Real.binEntropy ε + 3 * ε * Real.log q := by
  linarith [AuxNs1232.aux_le_lem_3715 h0 h hε' ha hab]

private theorem log_le_lem_750 (h : ZmodDistNnrealStruct ζ κ κ₁ l) {E : Fin 2 → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hi : Indep (fun ω α => E α ω) (aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂)))
    {ε : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2) :
    aux_sym_10020.aux_sym_6129 (zeta ζ (shift E q l₁ l₂ 0)) (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂) ≤ 3 / 2 * l * (n * κ₁) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  have aux_sym_3213 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have aux_sym_8345 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have Npos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
  have hN : p ^ n ≤ q := by
    have : ((p ^ n : ℕ) : ℝ) ≤ q := by push_cast; nlinarith
    exact_mod_cast this
  have h_step_22229 : ((p ^ n : ℕ) : ℝ) / q ≤ ε := by rw [div_le_iff₀ aux_sym_3213]; push_cast; linarith
  obtain ⟨Y, h_step_9267, hA, h_step_7981, h_step_38122, hpr⟩ := AuxNs1232.aux_lem_5303 (N := p ^ n) hq hl hN hi
  have aux_sym_8804 := hpr.trans h_step_22229
  have h_step_18636 := aux_lem_6062 q l₁ l₂
  have aux_sym_5191 : aux_sym_1256.Loc (aux_sym_1256.aux_sym_352 Y (aux_sym_5312 q l₂)) := h_step_38122.2.1
  have hi' : Indep (fun ω α => E α ω) (aux_sym_1256.aux_sym_352 (fun ω => (Y ω : ZMod (p ^ n)))
      (aux_sym_1256.aux_sym_352 (fun ω => Y ω / p ^ n) (aux_sym_5312 q l₂))) :=
    h_step_38122.mono (aux_sym_1256.aux_sym_1069.aux_lem_22342 _) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      simp [e₁, e₂]
  have cc : ((3 / 2 * l : ℝ≥0) : ℝ) = 3 / 2 * (l : ℝ) := by push_cast; ring
  have exact := le_of_zmod_nnreal_lem_22 h hE hA h_step_7981 hi' (3 / 2 * l)
  rw [cc] at exact
  have u0 : AuxNs2909 (E 0) := (aux_sym_1256.aux_iff_lem_1763.1 hE).1 0
  have us : AuxNs2909 (shift E q l₁ l₂ 0) := (aux_sym_1256.aux_iff_lem_1763.1 (aux_lem_19588 hE hi).1).1 0
  have i0 : Indep (fun ω => (Y ω : ZMod (p ^ n))) (E 0) :=
    (hi'.mono (fun _ _ e => congrFun e 0) (aux_sym_1256.aux_sym_1069.aux_sym_10186 _ _)).symm
  have h_step_54976 : AuxNs2909 fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω :=
    (aux_sym_1256.aux_sym_3104.1 (AuxNs1232.aux_lem_3356 (aux_sym_1256.aux_sym_3104.2 ⟨hA, u0, i0⟩))).1
  set B := Real.binEntropy ε + 3 * ε * Real.log q with hB
  have d₁ : dist (zeta ζ (shift E q l₁ l₂ 0)) (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) ≤ 4 * l * √B := by
    refine (dist_le_of_zmod_lem_13 h us h_step_54976).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
    have e : (fun ω => shift E q l₁ l₂ 0 ω - ((Y ω : ZMod (p ^ n)) + E 0 ω)) =
        fun ω => ((aux_sym_5312 q l₁ ω : ℕ) : ZMod (p ^ n)) - (Y ω : ZMod (p ^ n)) := by
      funext ω
      simp only [shift, Matrix.cons_val_zero]
      ring
    have aux_sym_4925 : aux_sym_1256.Loc fun ω => ((aux_sym_5312 q l₁ ω : ℕ) : ZMod (p ^ n)) - (Y ω : ZMod (p ^ n)) :=
      (h_step_18636.aux_sym_352 aux_sym_5191).comp fun x => ((x.1.1 : ℕ) : ZMod (p ^ n)) - (x.2.1 : ZMod (p ^ n))
    have aux_sym_2382 : (aux_sym_1256.aux_sym_297 fun ω => ((aux_sym_5312 q l₁ ω : ℕ) : ZMod (p ^ n)) - (Y ω : ZMod (p ^ n)) ≠ 0) ≤ ε :=
      (AuxNs1232.aux_le_lem_3747 fun ω aux_sym_8036 heq => aux_sym_8036 (by rw [heq, sub_self])).trans aux_sym_8804
    rw [e]
    refine (aux_sym_1256.log_card_le_lem_33 aux_sym_4925 0).trans (log_le_lem_80 (AuxNs1232.aux_sym_9130 _) aux_sym_2382 hε' ?_ ?_)
    · exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    · rw [ZMod.card]
      have : Real.log ((p ^ n : ℕ) : ℝ) ≤ Real.log q := Real.log_le_log (by exact_mod_cast Nat.pos_of_neZero _)
        (by exact_mod_cast hN)
      linarith

  have h_step_1927 := eq_of_zmod_lem_376 h hE
  have h_step_42186 : 0 ≤ (n : ℝ) * κ := by nlinarith [sq_nonneg (aux_sym_10020.aux_sym_2804 (aux_decl_421 ζ E))]
  have aux_sym_1319 := (log_eq_of_nnreal_lem_2 W l hq hl).1
  have h_step_8662 := Real.sq_sqrt h_step_42186
  have sq := Real.sq_sqrt aux_sym_8345
  have aux_sym_8061 : aux_sym_10020.aux_sym_2804 (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂) ≤ 3 * (√(n * κ) + l * √(Real.log q)) := by
    have aux_sym_9805 : aux_sym_10020.aux_sym_2804 (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂) ≤ aux_sym_10020.aux_sym_2804 (aux_decl_421 ζ E) + aux_sym_10020.aux_sym_2804 (nnrealDef_88 W l q l₁ l₂) := by
      have := aux_sym_10020.dist_lem_19 (aux_decl_421 ζ E) (nnrealDef_88 W l q l₁ l₂) 0 0
      rwa [aux_sym_10020.aux_sym_4274] at this
    have a : aux_sym_10020.aux_sym_2804 (aux_decl_421 ζ E) ≤ 3 * √(n * κ) := by
      refine (pow_le_pow_iff_left₀ (aux_sym_10020.aux_sym_6881 _) (by positivity) two_ne_zero).1 ?_
      rw [h_step_1927, mul_pow, h_step_8662]
      linarith
    have b : aux_sym_10020.aux_sym_2804 (nnrealDef_88 W l q l₁ l₂) ≤ 3 * (l * √(Real.log q)) := by
      refine (pow_le_pow_iff_left₀ (aux_sym_10020.aux_sym_6881 _) (by positivity) two_ne_zero).1 ?_
      rw [aux_sym_1319, mul_pow, mul_pow, sq]
      have X := mul_nonneg (sq_nonneg (l : ℝ)) aux_sym_8345
      linarith
    linarith
  have h_step_47695 : aux_sym_5829 W (3 / 2 * l) (aux_sym_1256.aux_sym_352 (fun ω => (Y ω : ZMod (p ^ n)))
      (aux_sym_1256.aux_sym_352 (fun ω => Y ω / p ^ n) (aux_sym_5312 q l₂))) = aux_sym_5829 W (3 / 2 * l) (aux_sym_1256.aux_sym_352 Y (aux_sym_5312 q l₂)) := by
    unfold aux_sym_5829
    refine congrArg _ (aux_sym_1256.aux_eq_lem_12077 (fun ω ω' e => ?_) fun ω ω' e => ?_)
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      simp [e₁, e₂]
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      obtain ⟨e₃, e₄⟩ := Prod.mk.inj e₂
      have v : ((Y ω : ℕ) : ZMod (p ^ n)).val = ((Y ω' : ℕ) : ZMod (p ^ n)).val := congrArg ZMod.val e₁
      simp only [ZMod.val_natCast] at v
      simp only [aux_sym_1256.aux_sym_352, Prod.mk.injEq]
      have e₅ : Y ω / p ^ n = Y ω' / p ^ n := e₃
      exact ⟨by rw [← Nat.div_add_mod (Y ω) (p ^ n), ← Nat.div_add_mod (Y ω') (p ^ n), e₅, v], e₄⟩
  have h_step_40311 : (aux_sym_1256.aux_sym_297 fun ω => aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂) ω ≠ aux_sym_1256.aux_sym_352 Y (aux_sym_5312 q l₂) ω) ≤ ε :=
    (AuxNs1232.aux_le_lem_3747 fun ω aux_sym_8036 heq => aux_sym_8036 (by simp [aux_sym_1256.aux_sym_352, heq])).trans aux_sym_8804
  have h_step_26898 : (aux_sym_1256.aux_sym_297 fun ω => aux_sym_1256.aux_sym_352 Y (aux_sym_5312 q l₂) ω ≠ aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂) ω) ≤ ε :=
    (AuxNs1232.aux_le_lem_3747 fun ω aux_sym_8036 heq => aux_sym_8036 (by simp [aux_sym_1256.aux_sym_352, heq])).trans aux_sym_8804
  have lq : Real.log ((q * q : ℕ) : ℝ) ≤ 3 * Real.log q := by
    push_cast
    rw [Real.log_mul aux_sym_3213.ne' aux_sym_3213.ne']
    linarith
  have h_step_10026 : 0 ≤ Real.log ((q * q : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity))
  have aux_sym_637 := aux_le_lem_7473 (Z := aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂)) fun ω =>
    ⟨AuxNs1232.aux_lt_lem_379 hq l₁ ω, AuxNs1232.aux_lt_lem_379 hq l₂ ω⟩
  have aux_sym_10653 := aux_le_lem_7473 (Z := aux_sym_1256.aux_sym_352 Y (aux_sym_5312 q l₂)) fun ω => ⟨h_step_9267 ω, AuxNs1232.aux_lt_lem_379 hq l₂ ω⟩
  have swap : aux_sym_1256.H (aux_sym_1256.aux_sym_352 (aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂)) (aux_sym_1256.aux_sym_352 Y (aux_sym_5312 q l₂))) =
      aux_sym_1256.H (aux_sym_1256.aux_sym_352 (aux_sym_1256.aux_sym_352 Y (aux_sym_5312 q l₂)) (aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂))) :=
    le_antisymm (aux_sym_1256.aux_le_lem_9674 (aux_sym_5191.aux_sym_352 h_step_18636) fun _ _ e => by
        simp only [aux_sym_1256.aux_sym_352] at e ⊢; rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2])
      (aux_sym_1256.aux_le_lem_9674 (h_step_18636.aux_sym_352 aux_sym_5191) fun _ _ e => by
        simp only [aux_sym_1256.aux_sym_352] at e ⊢; rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2])
  have t₁ := (aux_sym_1256.log_le_lem_851 h_step_18636 aux_sym_5191 aux_sym_637).trans (log_le_lem_80 (AuxNs1232.aux_sym_9130 _) h_step_40311 hε' h_step_10026 lq)
  have t₂ := (aux_sym_1256.log_le_lem_851 aux_sym_5191 h_step_18636 aux_sym_10653).trans (log_le_lem_80 (AuxNs1232.aux_sym_9130 _) h_step_26898 hε' h_step_10026 lq)
  rw [← swap] at t₂
  have aux_sym_2935 : dist (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂)
      (aux_decl_421 ζ E ⊞₂ aux_sym_5829 W (3 / 2 * l) (aux_sym_1256.aux_sym_352 (fun ω => (Y ω : ZMod (p ^ n)))
      (aux_sym_1256.aux_sym_352 (fun ω => Y ω / p ^ n) (aux_sym_5312 q l₂)))) ≤ 3 * l * √B := by
    refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, zero_add, h_step_47695, aux_eq_lem_5594]
    refine (dist_le_lem_40 W _ h_step_18636 aux_sym_5191).trans ?_
    rw [cc]
    have s₁ := Real.sqrt_le_sqrt t₁
    have s₂ := Real.sqrt_le_sqrt t₂
    have : (0 : ℝ) ≤ 3 / 2 * l := by positivity
    calc 3 / 2 * (l : ℝ) * (_ + _) ≤ 3 / 2 * l * (√B + √B) := mul_le_mul_of_nonneg_left (add_le_add s₁ s₂) this
      _ = 3 * l * √B := by ring
  have q₁ := aux_sym_10020.dist_le_lem_38 (zeta ζ (shift E q l₁ l₂ 0)) (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω)
    (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂) 0
  have q₂ := aux_sym_10020.dist_le_lem_38 (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) 0 (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂)
    (aux_decl_421 ζ E ⊞₂ aux_sym_5829 W (3 / 2 * l) (aux_sym_1256.aux_sym_352 (fun ω => (Y ω : ZMod (p ^ n)))
      (aux_sym_1256.aux_sym_352 (fun ω => Y ω / p ^ n) (aux_sym_5312 q l₂))))
  simp only [aux_sym_10020.aux_eq_zero_lem_235, aux_sym_10020.aux_eq_zero_lem_1076, sub_zero, add_zero] at q₁ q₂
  have aux_sym_8270 : dist (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) 0 = √(n * κ) := aux_eq_lem_4966 h h_step_54976
  rw [aux_sym_8270] at q₂
  have m₁ := mul_le_mul d₁ aux_sym_8061 (aux_sym_10020.aux_sym_6881 _) (by positivity)
  have m₂ := mul_le_mul_of_nonneg_left aux_sym_2935 (Real.sqrt_nonneg (n * κ))
  have e₁ : 0 ≤ (l : ℝ) * √B * √(n * κ) := by positivity
  have e₂ : 0 ≤ (l : ℝ) * √B * (l * √(Real.log q)) := by positivity
  have hd : dist (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂) 0 = aux_sym_10020.aux_sym_2804 (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂) := rfl
  rw [hd] at q₁
  have f₁ : aux_sym_10020.aux_sym_6129 (zeta ζ (shift E q l₁ l₂ 0)) (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂) ≤ 3 / 2 * l * (n * κ₁) +
      4 * l * √B * (3 * (√(n * κ) + l * √(Real.log q))) + √(n * κ) * (3 * l * √B) := by
    linarith
  have f₂ : 4 * l * √B * (3 * (√(n * κ) + l * √(Real.log q))) + √(n * κ) * (3 * l * √B) ≤
      30 * l * √B * (√(n * κ) + l * √(Real.log q)) := by
    ring_nf
    ring_nf at e₁ e₂
    linarith
  linarith

theorem log_le_of_zmod_dist_lem (h : ZmodDistNnrealStruct ζ κ κ₁ l) {E : Fin 2 → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hi : Indep (fun ω α => E α ω) (aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂)))
    {ε δ : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2)
    (hδ : dist (aux_decl_254 p (aux_sym_5246 _) (fun v => aux_sym_10578 ζ E v ⊞₂ aux_decl_311 W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂) ≤ δ) :
    2 * (n * κ) - 3 / 2 * l * (n * κ₁) ≤ √(n * κ) * (2 * δ + 2 * l * √(Real.log 2)) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  obtain ⟨hs, his⟩ := aux_lem_19588 hE hi
  have lower := aux_eq_lem_2451 h hs his
  have upper := log_le_lem_750 h hE hq hl hi hε hε'
  have four := dist_log_le_of_zmod_lem_3 h hE hq hi hδ
  have aux_sym_1413 := aux_sym_10020.dist_le_lem_38 (zeta ζ (shift E q l₁ l₂ 0)) 0 (aux_decl_421 ζ (shift E q l₁ l₂) ⊞₂ nnrealDef_88 W l q l₁ l₂)
    (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂)
  simp only [aux_sym_10020.aux_eq_zero_lem_1076, sub_zero, add_zero] at aux_sym_1413
  have aux_sym_8270 : dist (zeta ζ (shift E q l₁ l₂ 0)) 0 = √(n * κ) := aux_eq_lem_4966 h ((aux_sym_1256.aux_iff_lem_1763.1 hs).1 0)
  rw [aux_sym_8270] at aux_sym_1413
  have m := mul_le_mul_of_nonneg_left four (Real.sqrt_nonneg (n * κ))
  linarith

end aux_sym_4249.AuxNs1028
