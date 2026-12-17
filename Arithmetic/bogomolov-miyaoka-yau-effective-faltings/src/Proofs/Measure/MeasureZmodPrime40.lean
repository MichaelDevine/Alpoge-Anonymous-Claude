module

public import Proofs.Measure.MeasureZmodFilter2
import Proofs.Metric.ZmodPrimeDist5
import Proofs.Measure.MeasureSubgroupFilter4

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
  funext v
  fin_cases v <;> rfl
omit [NeZero p] in
private theorem eq_of_zmod_lem_351 (E : Fin 2 → aux_sym_1797 → ZMod (p ^ n)) : aux_decl_421 ζ E = ζ E (aux_sym_1114 n ![2, 1]) := rfl
private theorem eq_of_zmod_lem_376 (h : ZmodDistNnrealStruct ζ κ κ₁ l) {E : Fin 2 → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω) :
    aux_sym_10020.aux_sym_2804 (aux_decl_421 ζ E) ^ 2 = 5 * (n * κ) := by
  rw [← aux_sym_2604, eq_of_zmod_lem_351, sum_eq_of_nnreal_lem_21 h hE]
  norm_num

theorem of_zmod_lem_226 (h : ZmodDistNnrealStruct ζ κ κ₁ l) {E : Fin 2 → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω) :
    let hP := aux_decl_254 p (aux_sym_5246 _) (aux_sym_10578 ζ E) (0 : AlgebraicClosure (ZMod p))
    dist hP (aux_decl_421 ζ E) ^ 2 ≤ 5 * (n * κ) - aux_sym_10020.aux_sym_2804 hP ^ 2 := by
  intro hP
  have three := aux_lem_19279 W.mass p (zeta ζ (E 0)) (zeta ζ fun ω => E 0 ω + E 1 ω) (zeta ζ (E 1))
  have split : aux_decl_421 ζ E = zeta ζ (E 0) ⊞₂ (zeta ζ (E 0) ⊞₂ zeta ζ (E 1)) := by
    rw [eq_of_zmod_lem_246 h hE, ← aux_eq_lem_6764 h hE, ← h.add E _ _ hE, ← eq_of_nnreal_lem_228, eq_of_zmod_lem_351]
    congr 2
    funext α
    fin_cases α <;> norm_num
  rw [eq_of_zmod_lem_227 h (aux_lem_21941.1 hE), ← eq_of_zmod_lem_169] at three
  have aux_sym_5369 := aux_lem_27896 hP (zeta ζ (E 0)) (zeta ζ (E 0) ⊞₂ zeta ζ (E 1))
  rw [← split, aux_sym_876 hP (zeta ζ _), aux_sym_876 hP (_ ⊞₂ _)] at aux_sym_5369
  rw [dist_lem, eq_of_zmod_lem_376 h hE]
  linarith

section h_step_54916
variable (h : ZmodDistNnrealStruct ζ κ κ₁ l) {E : Fin 2 → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω)
  {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hi : Indep (fun ω α => E α ω) (aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂)))

private def auxDef_11903 (q l₁ l₂ : ℕ) : Fin 3 → aux_sym_1797 → ℕ := ![aux_sym_5312 q l₁, fun ω => aux_sym_5312 q l₁ ω + aux_sym_5312 q l₂ ω, aux_sym_5312 q l₂]
private theorem aux_lem_23442 (v : Fin 3) : aux_sym_1256.auxDef_10189 (auxDef_11903 q l₁ l₂ v) (aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  fin_cases v <;> simp [auxDef_11903, e₁, e₂]
private def shift (E : Fin 2 → aux_sym_1797 → ZMod (p ^ n)) (q l₁ l₂ : ℕ) (α : Fin 2) (ω : aux_sym_1797) : ZMod (p ^ n) :=
  E α ω + ![(aux_sym_5312 q l₁ ω : ZMod (p ^ n)), aux_sym_5312 q l₂ ω] α

omit [NeZero p] in
include hq hi in
private theorem dist_log_le_lem_43 (z : Fin 3 → W.M.F) :
    ∑ v, dist (z v ⊞₂ aux_sym_5829 W l (auxDef_11903 q l₁ l₂ v)) (z v ⊞₂ aux_decl_311 W l q l₁ l₂ v) ≤ l * √(Real.log 2) := by
  have loc : Loc fun ω => aux_sym_5312 q l₁ ω + aux_sym_5312 q l₂ ω := hi.2.1.aux_decl_1006 (aux_lem_23442 1)
  have carry : dist (aux_sym_1256.aux_sym_9505 W fun ω => aux_sym_5312 q l₁ ω + aux_sym_5312 q l₂ ω) (aux_sym_1256.aux_sym_9505 W fun ω => (aux_sym_5312 q l₁ ω + aux_sym_5312 q l₂ ω) % q) ≤
      √(Real.log 2) := by
    refine Real.le_sqrt_of_sq_le ((aux_sym_1256.dist_eq_lem_110 loc fun _ _ e => congrArg (· % q) e).trans_le (log_le_lem_408 loc ?_))
    intro ω
    linarith [aux_lt_lem_379 hq l₁ ω, aux_lt_lem_379 hq l₂ ω]
  have one := dist_lem_19 (z 1) (aux_sym_5829 W l (auxDef_11903 q l₁ l₂ 1)) (z 1) (aux_decl_311 W l q l₁ l₂ 1)
  rw [dist_self, zero_add] at one
  rw [Fin.sum_univ_three, show aux_decl_311 W l q l₁ l₂ 0 = aux_sym_5829 W l (auxDef_11903 q l₁ l₂ 0) from rfl,
    show aux_decl_311 W l q l₁ l₂ 2 = aux_sym_5829 W l (auxDef_11903 q l₁ l₂ 2) from rfl, dist_self, dist_self, zero_add, add_zero]
  exact one.trans ((aux_sym_10020.dist_eq_of_nnreal_lem l _ _).trans_le (mul_le_mul_of_nonneg_left carry l.2))

include h hE hi in
private theorem aux_eq_lem_7537 {g : aux_sym_4202} (hg : ∀ α, aux_decl_574 g (E α) = shift E q l₁ l₂ α)
    (hW : aux_decl_574 g (aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂)) = aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂)) (v : Fin 3) :
    g • (aux_sym_10578 ζ E v ⊞₂ aux_sym_5829 W l (auxDef_11903 q l₁ l₂ v)) = aux_sym_10578 ζ E v ⊞₂ aux_sym_5829 W l (auxDef_11903 q l₁ l₂ v) := by
  obtain ⟨u₀, u₁, -⟩ := aux_sym_1256.aux_sym_3104.1 (aux_lem_21941.1 hE)
  have u : ∀ v, AuxNs2909 (![E 0, E 0 + E 1, E 1] v) := fun v => by
    fin_cases v
    exacts [u₀, (aux_sym_1256.aux_sym_3104.1 (aux_lem_3356 (aux_lem_21941.1 hE))).1, u₁]
  have ind : Indep (![E 0, E 0 + E 1, E 1] v) (auxDef_11903 q l₁ l₂ v) := hi.mono (fun ω ω' e => by
    fin_cases v <;> simp [congrFun e 0, congrFun e 1]) (aux_lem_23442 v)
  have move : aux_decl_574 g (![E 0, E 0 + E 1, E 1] v) = fun ω => ![E 0, E 0 + E 1, E 1] v ω + auxDef_11903 q l₁ l₂ v ω := by
    funext ω
    have h₀ := congrFun (hg 0) ω
    have h₁ := congrFun (hg 1) ω
    simp only [Function.comp_apply, shift] at h₀ h₁
    fin_cases v <;> simp [auxDef_11903, h₀, h₁, add_add_add_comm]
  rw [aux_sym_1256.aux_sym_5795, (of_nnreal_lem_334 l ind.2.1).2.mono (aux_lem_23442 v) g hW]
  exact (congrArg (· ⊞₂ _) ((aux_eq_lem_7483 h (u v) g).trans (congrArg _ move))).trans (eq_of_zmod_lem_322 h (u v) ind Nat.cast)

omit [Fact p.Prime] in
include hE hi in
private theorem aux_lem_19588 : (AuxNs2909 fun ω α => shift E q l₁ l₂ α ω) ∧
    Indep (fun ω α => shift E q l₁ l₂ α ω) (aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂)) :=
  hi.aux_sym_4519 hE fun w => Equiv.addRight ![(w.1 : ZMod (p ^ n)), w.2]

include h hE hq hi in
private theorem dist_log_le_of_zmod_lem_3 {δ : ℝ}
    (hδ : dist (aux_decl_254 p (aux_sym_5246 _) (fun v => aux_sym_10578 ζ E v ⊞₂ aux_decl_311 W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂) ≤ δ) :
    dist (aux_decl_421 ζ (shift E q l₁ l₂) ⊞₂ nnrealDef_88 W l q l₁ l₂) (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂) ≤
      2 * δ + 2 * l * √(Real.log 2) := by
  obtain ⟨g, hg, hW⟩ := aux_sym_1256.aux_lem_23983 hE hi fun w => Equiv.addRight ![(w.1 : ZMod (p ^ n)), w.2]
  have hg' : ∀ α, aux_decl_574 g (E α) = shift E q l₁ l₂ α := fun α => funext fun ω => congrFun (congrFun hg ω) α
  set h₀ := aux_decl_254 p (aux_sym_5246 _) (fun v => aux_sym_10578 ζ E v ⊞₂ aux_sym_5829 W l (auxDef_11903 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)) with hh₀
  have fix : g • h₀ = h₀ := by
    rw [hh₀, aux_eq_lem_9876 p W g aux_injective_lem_281]
    simp only [aux_eq_lem_7537 h hE hi hg' hW]
  have move : g • (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂) = aux_decl_421 ζ (shift E q l₁ l₂) ⊞₂ nnrealDef_88 W l q l₁ l₂ := by
    rw [aux_sym_1256.aux_sym_5795, nnrealDef_88, (of_nnreal_lem_334 _ hi.2.1).2 g hW, eq_of_zmod_lem_351, h.aux_sym_2144 E _ g hE, funext hg', eq_of_zmod_lem_351]
  have aux_sym_3679 : dist h₀ (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂) ≤ l * √(Real.log 2) + δ := (dist_triangle _ _ _).trans
    (add_le_add ((dist_sum_le_lem_23 W.mass p aux_injective_lem_281 _ _ _).1.trans (dist_log_le_lem_43 hq hi _)) hδ)
  have aux_sym_827 : dist h₀ (g • (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂)) = dist h₀ (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂) := by
    rw [← _root_.dist_smul g h₀ (_ ⊞₂ _), fix]
  rw [← move]
  linarith [dist_triangle_left (g • (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂)) (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂) h₀]

include h hE hi in
private theorem aux_eq_lem_2451 : aux_sym_10020.aux_sym_6129 (zeta ζ (E 0)) (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂) = 2 * (n * κ) := by
  have := eq_of_nnreal_lem_95 h hE hi (aux_lem_2502 _) (of_nnreal_lem_334 (3 / 2 * l) hi.2.1) (aux_sym_1114 n (Pi.single 0 1)) (aux_sym_1114 n ![2, 1])
  rw [aux_sym_4274, sum_eq_of_nnreal_lem_21 h hE, aux_eq_lem_6764 h hE] at this
  simpa using! this

include h hE in
private theorem le_of_zmod_nnreal_lem_22 {Δ : Type} {A : aux_sym_1797 → ZMod (p ^ n)} {Z : aux_sym_1797 → Δ} (hA : AuxNs2909 A) (h_step_7981 : Indep A Z)
    (hi : Indep (fun ω α => E α ω) (aux_sym_1256.aux_sym_352 A Z)) (c : ℝ≥0) :
    aux_sym_10020.aux_sym_6129 (zeta ζ fun ω => A ω + E 0 ω) (aux_decl_421 ζ E ⊞₂ aux_sym_5829 W c (aux_sym_1256.aux_sym_352 A Z)) ≤ c * (n * κ₁) := by
  have u₀ : AuxNs2909 (E 0) := (aux_sym_1256.aux_sym_3104.1 (aux_lem_21941.1 hE)).1
  have u : AuxNs2909 (aux_sym_1256.aux_sym_352 A (E 0)) := aux_sym_1256.aux_sym_3104.2
    ⟨hA, u₀, hi.symm.mono (fun _ _ e => congrArg Prod.fst e) fun _ _ e => congrFun e 0⟩
  have aux_sym_5055 : aux_sym_1256.aux_sym_10166 W (aux_sym_1256.aux_sym_352 A Z) (zeta ζ A) := aux_lem_6944 h hA fun _ _ e => congrArg Prod.fst e
  have fL : aux_sym_1256.aux_sym_10166 W (aux_sym_1256.aux_sym_352 A Z) (aux_sym_5829 W c (aux_sym_1256.aux_sym_352 A Z)) := of_nnreal_lem_334 c hi.2.1
  have aux_sym_10973 := dist_lem_19 (zeta ζ fun ω => A ω + E 0 ω) (zeta ζ (E 0)) (aux_decl_421 ζ E ⊞₂ aux_sym_5829 W c (aux_sym_1256.aux_sym_352 A Z)) (zeta ζ (E 0))
  rw [dist_self, add_zero, eq_of_zmod_lem_227 h u, aux_sym_7494 (zeta ζ A), ← aux_eq_lem_6764 h hE, eq_of_zmod_lem_351, eq_of_nnreal_lem_43 h hE hi fL] at aux_sym_10973
  have sq := pow_le_pow_left₀ dist_nonneg aux_sym_10973 2
  rw [h.prod E _ _ _ _ _ hE hi aux_sym_5055 fL, h.add E _ _ hE, aux_sym_7494 (ζ E _), dist_eq_lem_127, dist_lem, dist_lem,
    eq_of_nnreal_lem_116 h hA h_step_7981, aux_eq_lem_14774 h hA, aux_eq_lem_14774 h (aux_sym_1256.aux_sym_3104.1 (aux_lem_3356 u)).1,
    ← aux_sym_2604 (_ ⊞₂ _), eq_of_nnreal_lem_95 h hE hi fL fL, aux_sym_2604, aux_sym_2604] at sq
  rw [eq_of_zmod_lem_351]
  linarith

include h hE hq hi in
private theorem log_le_lem_750 (hl : l₁ ≠ l₂) {ε : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2) :
    aux_sym_10020.aux_sym_6129 (zeta ζ (shift E q l₁ l₂ 0)) (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂) ≤ 3 / 2 * l * (n * κ₁) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  have q0 : (0 : ℝ) < q := by positivity
  have hN : ((p ^ n : ℕ) : ℝ) ≤ q := by push_cast; linarith [mul_le_mul_of_nonneg_right hε' q0.le]
  have aux_sym_8345 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  obtain ⟨Y, h_step_9267, hA, h_step_7981, hY, aux_sym_3679⟩ := aux_lem_5303 (N := p ^ n) hq hl (by exact_mod_cast hN) hi
  replace aux_sym_3679 := aux_sym_3679.trans ((div_le_iff₀ q0).2 ((Nat.cast_pow p n).trans_le hε))
  set η := √(Real.binEntropy ε + 3 * ε * Real.log q)
  have aux_sym_2300 : ∀ {H π a : ℝ}, H ≤ Real.binEntropy π + π * a → 0 ≤ π → π ≤ ε → 0 ≤ a → a ≤ 3 * Real.log q →
      √H ≤ η := fun hH h0 hπ ha ha' =>
    Real.sqrt_le_sqrt (hH.trans ((aux_le_lem_3715 h0 hπ hε' ha ha').trans_eq (by ring)))
  have back : aux_sym_1256.auxDef_10189 (aux_sym_1256.aux_sym_352 Y (aux_sym_5312 q l₂))
      (aux_sym_1256.aux_sym_352 (fun ω => (Y ω : ZMod (p ^ n))) (aux_sym_1256.aux_sym_352 (fun ω => Y ω / p ^ n) (aux_sym_5312 q l₂))) := fun ω ω' e => by
    simp only [aux_sym_1256.aux_sym_352, Prod.mk.injEq, ZMod.natCast_eq_natCast_iff'] at e ⊢
    exact ⟨by rw [← Nat.div_add_mod (Y ω) (p ^ n), e.1, e.2.1, Nat.div_add_mod], e.2.2⟩
  have aux_sym_10442 : aux_sym_1256.auxDef_10189 (aux_sym_1256.aux_sym_352 (fun ω => (Y ω : ZMod (p ^ n))) (aux_sym_1256.aux_sym_352 (fun ω => Y ω / p ^ n) (aux_sym_5312 q l₂)))
      (aux_sym_1256.aux_sym_352 Y (aux_sym_5312 q l₂)) := fun ω ω' e => by
    simp only [aux_sym_1256.aux_sym_352, Prod.mk.injEq] at e ⊢
    simp only [e.1, e.2, and_self]
  have exact := le_of_zmod_nnreal_lem_22 h hE hA h_step_7981 (hY.mono (fun _ _ e => e) aux_sym_10442) (3 / 2 * l)
  rw [show aux_sym_5829 W _ _ = aux_sym_5829 W _ (aux_sym_1256.aux_sym_352 Y (aux_sym_5312 q l₂)) from congrArg (_ • ·) (aux_sym_1256.aux_eq_lem_12077 aux_sym_10442 back)] at exact
  have aux_sym_1377 : AuxNs2909 (shift E q l₁ l₂ 0) := (aux_sym_1256.aux_sym_3104.1 (aux_lem_21941.1 (aux_lem_19588 hE hi).1)).1
  have h_step_18807 : AuxNs2909 fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω := (aux_sym_1256.aux_sym_3104.1 (aux_lem_3356 (aux_sym_1256.aux_sym_3104.2
    ⟨hA, (aux_sym_1256.aux_sym_3104.1 (aux_lem_21941.1 hE)).1, hY.symm.mono (fun _ _ e => congrArg Prod.fst (aux_sym_10442 _ _ e))
      fun _ _ e => congrFun e 0⟩))).1
  have aux_sym_3501 : dist (zeta ζ (shift E q l₁ l₂ 0)) (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) ≤ 4 * l * η := by
    refine (dist_le_of_zmod_lem_13 h aux_sym_1377 h_step_18807).trans (mul_le_mul_of_nonneg_left (aux_sym_2300
      (aux_sym_1256.log_card_le_lem_33 ((aux_sym_1377.1.aux_sym_352 h_step_18807.1).comp fun x => x.1 - x.2) 0) (aux_sym_9130 _)
      ((aux_le_lem_3747 fun ω hω e => hω ?_).trans aux_sym_3679) (Real.log_natCast_nonneg _) ?_) (by positivity))
    · rw [ZMod.card]
      linarith [Real.log_le_log (by exact_mod_cast NeZero.pos (p ^ n)) hN]
    · simp [shift, e, add_comm]
  have aux_sym_3750 : ∀ {Z : aux_sym_1797 → ℕ}, (∀ ω, Z ω < q) → (Set.range (aux_sym_1256.aux_sym_352 Z (aux_sym_5312 q l₂))).ncard ≤ q ^ 2 := fun aux_sym_5944 => by
    refine (Set.ncard_le_ncard (t := ↑(Finset.range q ×ˢ Finset.range q)) ?_).trans_eq (by simp [sq])
    rintro _ ⟨ω, rfl⟩
    simp [aux_sym_5944 ω, aux_lt_lem_379 hq]
  have aux_sym_469 : Real.log (q ^ 2 : ℕ) ≤ 3 * Real.log q := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    linarith
  have aux_sym_3724 : dist (nnrealDef_88 W l q l₁ l₂) (aux_sym_5829 W (3 / 2 * l) (aux_sym_1256.aux_sym_352 Y (aux_sym_5312 q l₂))) ≤ 3 * l * η := by
    have h₁ := aux_sym_2300 (aux_sym_1256.log_le_lem_851 hi.2.1 hY.2.1 (aux_sym_3750 (aux_lt_lem_379 hq l₁))) (aux_sym_9130 _)
      ((aux_le_lem_3747 fun ω hω e => hω (Prod.ext e rfl)).trans aux_sym_3679) (Real.log_natCast_nonneg _) aux_sym_469
    have h₂ := aux_sym_2300 (aux_sym_1256.log_le_lem_851 hY.2.1 hi.2.1 (aux_sym_3750 h_step_9267)) (aux_sym_9130 _)
      ((aux_le_lem_3747 fun ω hω e => hω (Prod.ext e.symm rfl)).trans aux_sym_3679) (Real.log_natCast_nonneg _) aux_sym_469
    have swap := aux_sym_1256.aux_le_lem_9674 (hY.2.1.aux_sym_352 hi.2.1) (Z' := aux_sym_1256.aux_sym_352 (aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂)) (aux_sym_1256.aux_sym_352 Y (aux_sym_5312 q l₂)))
      fun _ _ e => congrArg Prod.swap e
    replace h₂ := (Real.sqrt_le_sqrt (sub_le_sub_right swap _)).trans h₂
    refine (dist_le_lem_40 W _ hi.2.1 hY.2.1).trans
      ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (NNReal.coe_nonneg _)).trans_eq ?_)
    push_cast
    ring
  have aux_sym_10535 : aux_sym_10020.aux_sym_2804 (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂) ≤ 3 * (√(n * κ) + l * √(Real.log q)) := by
    have h_step_42186 : 0 ≤ n * κ := aux_eq_lem_14774 h aux_sym_1377 ▸ sq_nonneg _
    have h₁ : aux_sym_10020.aux_sym_2804 (aux_decl_421 ζ E) ≤ 3 * √(n * κ) := abs_le_of_sq_le_sq' (by
      rw [eq_of_zmod_lem_376 h hE, mul_pow, Real.sq_sqrt h_step_42186]; linarith) (by positivity) |>.2
    have h₂ : aux_sym_10020.aux_sym_2804 (nnrealDef_88 W l q l₁ l₂) ≤ 3 * (l * √(Real.log q)) := abs_le_of_sq_le_sq' (by
      rw [(log_eq_of_nnreal_lem_2 W l hq hl).1, mul_pow, mul_pow, Real.sq_sqrt aux_sym_8345]
      linarith [mul_nonneg (sq_nonneg (l : ℝ)) aux_sym_8345]) (by positivity) |>.2
    have h₃ := dist_lem_19 (aux_decl_421 ζ E) (nnrealDef_88 W l q l₁ l₂) 0 0
    rw [aux_sym_4274] at h₃
    exact h₃.trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have c₁ := dist_le_lem_5 (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂) (zeta ζ (shift E q l₁ l₂ 0))
    (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω)
  have c₂ := dist_le_lem_5 (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂)
    (aux_decl_421 ζ E ⊞₂ aux_sym_5829 W (3 / 2 * l) (aux_sym_1256.aux_sym_352 Y (aux_sym_5312 q l₂)))
  have dp := dist_lem_19 (aux_decl_421 ζ E) (nnrealDef_88 W l q l₁ l₂) (aux_decl_421 ζ E) (aux_sym_5829 W (3 / 2 * l) (aux_sym_1256.aux_sym_352 Y (aux_sym_5312 q l₂)))
  rw [dist_self, zero_add] at dp
  rw [aux_sym_876 (_ ⊞₂ _), aux_sym_876 (_ ⊞₂ _)] at c₁
  rw [aux_eq_lem_4966 h h_step_18807] at c₂
  replace c₁ := c₁.trans (mul_le_mul aux_sym_10535 aux_sym_3501 dist_nonneg (by positivity))
  replace c₂ := c₂.trans (mul_le_mul_of_nonneg_left (dp.trans aux_sym_3724) (Real.sqrt_nonneg _))
  have pos₁ : 0 ≤ l * η * √(n * κ) := by positivity
  have pos₂ : 0 ≤ l * η * (l * √(Real.log q)) := by positivity
  push_cast at exact
  linarith

end h_step_54916

theorem log_le_of_zmod_dist_lem (h : ZmodDistNnrealStruct ζ κ κ₁ l) {E : Fin 2 → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hi : Indep (fun ω α => E α ω) (aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂)))
    {ε δ : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2)
    (hδ : dist (aux_decl_254 p (aux_sym_5246 _) (fun v => aux_sym_10578 ζ E v ⊞₂ aux_decl_311 W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂) ≤ δ) :
    2 * (n * κ) - 3 / 2 * l * (n * κ₁) ≤ √(n * κ) * (2 * δ + 2 * l * √(Real.log 2)) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  obtain ⟨h_step_42058, hi'⟩ := aux_lem_19588 hE hi
  have aux_sym_10973 := dist_le_lem_5 (zeta ζ (shift E q l₁ l₂ 0)) (aux_decl_421 ζ (shift E q l₁ l₂) ⊞₂ nnrealDef_88 W l q l₁ l₂)
    (aux_decl_421 ζ E ⊞₂ nnrealDef_88 W l q l₁ l₂)
  rw [aux_eq_lem_2451 h h_step_42058 hi', aux_eq_lem_4966 h (aux_sym_1256.aux_sym_3104.1 (aux_lem_21941.1 h_step_42058)).1] at aux_sym_10973
  linarith [log_le_lem_750 h hE hq hi hl hε hε',
    mul_le_mul_of_nonneg_left (dist_log_le_of_zmod_lem_3 h hE hq hi hδ) (Real.sqrt_nonneg (n * κ))]

end aux_sym_4249.AuxNs1028
