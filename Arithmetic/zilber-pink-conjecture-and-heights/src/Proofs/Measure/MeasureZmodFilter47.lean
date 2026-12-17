module

public import Proofs.Measure.MeasureDetPrimeNe3
public import Proofs.Measure.MeasureZmodPrimeLe52
public import Proofs.General.AuxModule39
public import Proofs.Matrix.MatrixDetZmodEq25
import Proofs.Matrix.MatrixZmodPrimeEq30
import Proofs.Measure.MeasureMatrixEventuallyMem2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028
open _root_.aux_sym_4249 _root_.aux_sym_4249.AuxNs1028
open aux_sym_10020

def aux_sym_5312 (q l : ℕ) : aux_sym_1797 → ℕ := fun ω => ω (aux_sym_1256.aux_sym_225 q l)
def aux_decl_311 {K : Type} [Field K] (W : AuxStruct53 K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : Fin 3 → W.M.F :=
  ![aux_sym_5829 W l (aux_sym_5312 q l₁), aux_sym_5829 W l fun ω => (aux_sym_5312 q l₁ ω + aux_sym_5312 q l₂ ω) % q, aux_sym_5829 W l (aux_sym_5312 q l₂)]
def nnrealDef_88 {K : Type} [Field K] (W : AuxStruct53 K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : W.M.F :=
  aux_sym_5829 W (3 / 2 * l) (aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂))

def auxDef_12153 (q l₁ l₂ : ℕ) : Fin 3 → aux_sym_1797 → ℕ := ![aux_sym_5312 q l₁, fun ω => (aux_sym_5312 q l₁ ω + aux_sym_5312 q l₂ ω) % q, aux_sym_5312 q l₂]
def aux_sym_8321 (q l₁ l₂ : ℕ) : Finset aux_sym_247 := {aux_sym_1256.aux_sym_225 q l₁, aux_sym_1256.aux_sym_225 q l₂}
section AuxNs5963
variable {q l₁ l₂ : ℕ} {l : ℝ≥0}
theorem aux_lem_31703 {K : Type} [Field K] (W : AuxStruct53 K) (v : Fin 3) :
    aux_decl_311 W l q l₁ l₂ v = aux_sym_5829 W l (auxDef_12153 q l₁ l₂ v) := by
  fin_cases v <;> rfl
theorem aux_lem_1273 : DependsOn (aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂)) (aux_sym_8321 q l₁ l₂ : Set aux_sym_247) :=
  fun _ _ h => by
    simp [aux_sym_8321] at h
    simp [aux_sym_1256.aux_sym_352, aux_sym_5312, h]
theorem aux_lem_2400 (v : Fin 3) : DependsOn (auxDef_12153 q l₁ l₂ v) (aux_sym_8321 q l₁ l₂ : Set aux_sym_247) :=
  fun _ _ h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (aux_lem_1273 h)
    fin_cases v <;> simp [auxDef_12153, h₁, h₂]
theorem aux_eq_lem_13001 {A : aux_sym_279} (P : Nat.Primes) (v : Fin 3) :
    A.auxDef_6224 P (aux_decl_311 A.toAuxStruct53 l q l₁ l₂ v) = aux_decl_311 (A.res P) l q l₁ l₂ v := by
  simp only [aux_lem_31703]
  exact aux_eq_lem_13279 P ⟨_, aux_lem_2400 v⟩
theorem aux_eq_lem_14263 {A : aux_sym_279} (P : Nat.Primes) :
    A.auxDef_6224 P (nnrealDef_88 A.toAuxStruct53 l q l₁ l₂) = nnrealDef_88 (A.res P) l q l₁ l₂ :=
  aux_eq_lem_13279 P ⟨_, aux_lem_1273⟩
private theorem aux_eq_lem_16385 (hq : 2 ≤ q) (a : ℕ) : aux_sym_5312 q a = fun ω => (aux_sym_1256.aux_sym_271 q a ω).val := by
  funext ω
  simp only [aux_sym_5312, aux_sym_1256.aux_sym_271, ZMod.val_natCast]
  exact (Nat.mod_eq_of_lt ((ω _).2.trans_eq (Nat.sub_add_cancel hq))).symm
private theorem aux_lem_33406 [NeZero q] (hq : 2 ≤ q) (h : l₁ ≠ l₂) :
    AuxNs2909 (aux_sym_1256.aux_sym_352 (aux_sym_1256.aux_sym_271 q l₁) (aux_sym_1256.aux_sym_271 q l₂)) :=
  AuxNs2364.aux_lem_15813 (aux_sym_1256.aux_lem_25377 hq ⟨![l₁, l₂], fun a b e => by
    fin_cases a <;> fin_cases b <;> simp_all⟩) (fun w => (w 0, w 1)) (fun _ _ => rfl)
    fun c => ⟨![c.1, c.2], rfl⟩
private theorem aux_lem_641 [NeZero q] {U V : aux_sym_1797 → ZMod q} (h : AuxNs2909 (aux_sym_1256.aux_sym_352 U V))
    (v : Fin 3) :
    AuxNs2909 (![U, U + V, V] v) ∧ aux_sym_1256.auxDef_10189 (![U, U + V, V] v) (aux_sym_1256.aux_sym_352 U V) := by
  refine ⟨?_, fun a b e => ?_⟩
  · obtain ⟨hU, hV, -⟩ := aux_sym_1256.aux_sym_3104.1 h
    fin_cases v
    exacts [hU, AuxNs2364.aux_lem_3356 h, hV]
  · fin_cases v <;> simp_all
variable {K : Type} [Field K] (W : AuxStruct53 K)
private theorem aux_eq_lem_5146 {Γ Δ : Type} (Z : aux_sym_1797 → Γ) {f : Γ → Δ} (hf : Function.Injective f) :
    aux_sym_5829 W l (fun ω => f (Z ω)) = aux_sym_5829 W l Z :=
  congrArg (fun s => l • W.F (aux_sym_1917.F s)) (Setoid.ext fun _ _ => ⟨fun e => hf e, congrArg f⟩)
private theorem aux_lem_22414 {U V : aux_sym_1797 → ZMod q} (v : Fin 3) :
    ![aux_sym_5829 W l U, aux_sym_5829 W l (U + V), aux_sym_5829 W l V] v = aux_sym_5829 W l (![U, U + V, V] v) := by
  fin_cases v <;> rfl
private theorem aux_lem_24419 [NeZero q] (hq : 2 ≤ q) : aux_decl_311 W l q l₁ l₂ =
    ![aux_sym_5829 W l (aux_sym_1256.aux_sym_271 q l₁), aux_sym_5829 W l (aux_sym_1256.aux_sym_271 q l₁ + aux_sym_1256.aux_sym_271 q l₂),
      aux_sym_5829 W l (aux_sym_1256.aux_sym_271 q l₂)] := by
  funext v
  fin_cases v <;>
  · refine (congrArg (aux_sym_5829 W l) ?_).trans (aux_eq_lem_5146 W _ (ZMod.val_injective q))
    funext ω
    simp [aux_eq_lem_16385 hq, ZMod.val_add]
private theorem aux_lem_11212 [NeZero q] (hq : 2 ≤ q) :
    nnrealDef_88 W l q l₁ l₂ =
      aux_sym_5829 W (3 / 2 * l) (aux_sym_1256.aux_sym_352 (aux_sym_1256.aux_sym_271 q l₁) (aux_sym_1256.aux_sym_271 q l₂)) := by
  refine Eq.trans ?_ (aux_eq_lem_5146 W _ ((ZMod.val_injective q).prodMap (ZMod.val_injective q)))
  rw [nnrealDef_88, aux_eq_lem_16385 hq, aux_eq_lem_16385 hq]
  rfl
end AuxNs5963

theorem log_eq_of_nnreal_lem_2 {K : Type} [Field K] (W : AuxStruct53 K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 2 ≤ q)
    (h : l₁ ≠ l₂) :
    aux_sym_10020.aux_sym_2804 (nnrealDef_88 W l q l₁ l₂) ^ 2 = 9 / 2 * (l ^ 2 * Real.log q) ∧
    ∀ v, aux_sym_10020.aux_sym_2804 (aux_decl_311 W l q l₁ l₂ v) ^ 2 = l ^ 2 * Real.log q ∧
      aux_sym_10020.aux_sym_6129 (aux_decl_311 W l q l₁ l₂ v) (nnrealDef_88 W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := by
  haveI : NeZero q := ⟨by omega⟩
  have h2 := aux_lem_33406 hq h
  rw [aux_lem_11212 W hq, aux_lem_24419 W hq]
  refine ⟨?_, fun v => ?_⟩
  · rw [eq_of_nnreal_lem_545 W _ h2.1, h2.H, Fintype.card_prod, ZMod.card, ← sq, Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  obtain ⟨u, f⟩ := aux_lem_641 h2 v
  rw [aux_lem_22414, eq_of_nnreal_lem_545 W _ u.1, aux_sym_10020.aux_sym_876, eq_of_nnreal_lem_520 W _ _ h2.1 f, u.H, ZMod.card]
  exact ⟨rfl, by push_cast; ring⟩
theorem dist_log_le_of_nnreal_lem {K : Type} [Field K] (W : AuxStruct53 K) {l : ℝ≥0} {q l₁ l₂ ρ : ℕ} (hq : 2 ≤ q)
    (h : l₁ ≠ l₂) (hρ : 0 < ρ) (v : Fin 3) :
    dist (aux_sym_267 ρ (aux_decl_311 W l q l₁ l₂ v)) (aux_decl_311 W l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ := by
  haveI : NeZero q := ⟨by omega⟩
  have u := (aux_lem_641 (aux_lem_33406 hq h) v).1
  rw [aux_lem_24419 W hq, aux_lem_22414, dist_comm]
  simpa [u.H] using dist_le_of_nnreal_lem_46 W l u.1 hρ
theorem log_le_of_nnreal_lem_9 {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2]
    (W : AuxStruct53 K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂)
    (s : OnePoint K) :
    aux_sym_10020.aux_sym_2804 (aux_decl_254 2 (aux_sym_5246 K) (aux_decl_311 W l q l₁ l₂) s) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  haveI : NeZero q := ⟨by omega⟩
  rw [aux_lem_24419 W (by omega), AuxNs2364.aux_eq_lem_14086 2 W.mass]
  exact AuxNs2364.log_le_of_zmod_lem_5 W l (by omega) ho (aux_lem_33406 (by omega) h)
theorem log_le_of_nnreal_lem_10 {A : aux_sym_279} {d : AuxNs273 A} {C} (hA : d.aux_decl_646 C) (l : ℝ≥0) {q l₁ l₂ ρ : ℕ}
    (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) :
    aux_sym_10020.aux_sym_2804 (auxDef_205 A.mass (aux_sym_5246 ℚ) (fun v => aux_sym_267 ρ (aux_decl_311 A.toAuxStruct53 l q l₁ l₂ v)) (0, 1)) ≤
      √(9 / 2 * (l ^ 2 * Real.log q)) + 3 * (2 + 2 * (l ^ 2 * Real.log q) / ρ) := by
  refine (zmod_le_lem_31 hA (fun v => by simp only [aux_lem_31703]; exact aux_lem_17047 hA ⟨_, aux_lem_2400 v⟩)
    (fun v => aux_lem_5621 ρ _) ⟨2, Nat.prime_two⟩).trans
    ((dist_triangle _ (aux_decl_254 2 (aux_sym_5246 _) (aux_decl_311 (A.res ⟨2, Nat.prime_two⟩) l q l₁ l₂) (.some 0)) 0).trans ?_)
  rw [add_comm]
  refine add_le_add ((le_abs_self _).trans (Real.abs_le_sqrt (log_le_of_nnreal_lem_9 _ l hq ho h _)))
    ((dist_sum_le_lem_23 (A.res ⟨2, Nat.prime_two⟩).mass 2 aux_injective_lem_281 _ _ _).1.trans
      ((Finset.sum_le_sum fun v _ => (congrArg (dist · _) ((aux_eq_lem_10351 _ _).trans
        (congrArg (aux_sym_267 ρ) (aux_eq_lem_13001 _ v)))).trans_le (dist_log_le_of_nnreal_lem _ (by omega) h hρ v)).trans_eq ?_))
  simp
  ring
end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028
