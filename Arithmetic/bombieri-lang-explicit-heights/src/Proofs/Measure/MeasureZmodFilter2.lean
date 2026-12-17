module

public import Proofs.Measure.MeasureDetPrimeNe
public import Proofs.Measure.MeasureZmodPrimeLe11
public import Proofs.General.AuxModule39
public import Proofs.Matrix.MatrixDetZmodEq
import Proofs.Matrix.MatrixZmodPrimeEq4
import Proofs.Measure.MeasureMatrixEventuallyMem

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028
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
theorem aux_lem_31703 {K : Type} [Field K] (W : AuxStruct53 K) (v : Fin 3) : aux_decl_311 W l q l₁ l₂ v = aux_sym_5829 W l (auxDef_12153 q l₁ l₂ v) := by
  fin_cases v <;> rfl
theorem aux_lem_1273 : DependsOn (aux_sym_1256.aux_sym_352 (aux_sym_5312 q l₁) (aux_sym_5312 q l₂)) (aux_sym_8321 q l₁ l₂ : Set aux_sym_247) := fun ω ω' h => by
  simp only [aux_sym_1256.aux_sym_352, aux_sym_5312, h (aux_sym_1256.aux_sym_225 q l₁) (by simp [aux_sym_8321]), h (aux_sym_1256.aux_sym_225 q l₂) (by simp [aux_sym_8321])]
theorem aux_lem_2400 (v : Fin 3) : DependsOn (auxDef_12153 q l₁ l₂ v) (aux_sym_8321 q l₁ l₂ : Set aux_sym_247) := fun ω ω' h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (aux_lem_1273 h)
  fin_cases v <;> simp [auxDef_12153, h₁, h₂]

theorem aux_eq_lem_13001 {A : aux_sym_279} (P : Nat.Primes) (v : Fin 3) :
    A.auxDef_6224 P (aux_decl_311 A.toAuxStruct53 l q l₁ l₂ v) = aux_decl_311 (A.res P) l q l₁ l₂ v := by
  rw [aux_lem_31703, aux_lem_31703, aux_eq_lem_13279 P ⟨_, aux_lem_2400 v⟩]
theorem aux_eq_lem_14263 {A : aux_sym_279} (P : Nat.Primes) :
    A.auxDef_6224 P (nnrealDef_88 A.toAuxStruct53 l q l₁ l₂) = nnrealDef_88 (A.res P) l q l₁ l₂ :=
  aux_eq_lem_13279 P ⟨_, aux_lem_1273⟩

private theorem aux_eq_lem_16385 (hq : 2 ≤ q) (a : ℕ) : aux_sym_5312 q a = fun ω => (aux_sym_1256.aux_sym_271 q a ω).val := funext fun ω => by
  have lt : (ω (aux_sym_1256.aux_sym_225 q a) : ℕ) < q - 2 + 2 := (ω (aux_sym_1256.aux_sym_225 q a)).2
  exact (ZMod.val_cast_of_lt (lt.trans_eq (Nat.sub_add_cancel hq))).symm
private theorem aux_lem_33406 [NeZero q] (hq : 2 ≤ q) (h : l₁ ≠ l₂) : AuxNs2909 (aux_sym_1256.aux_sym_352 (aux_sym_1256.aux_sym_271 q l₁) (aux_sym_1256.aux_sym_271 q l₂)) :=
  AuxNs2364.aux_lem_15813 (aux_sym_1256.aux_lem_25377 hq ⟨![l₁, l₂], by simp [h]⟩) (fun w => (w 0, w 1)) (fun _ _ => rfl)
    fun c => ⟨![c.1, c.2], rfl⟩

variable {K : Type} [Field K] (W : AuxStruct53 K)
private theorem aux_eq_lem_5146 {Γ Δ : Type} (Z : aux_sym_1797 → Γ) {f : Γ → Δ} (hf : Function.Injective f) :
    aux_sym_5829 W l (fun ω => f (Z ω)) = aux_sym_5829 W l Z :=
  congrArg (l • ·) (aux_sym_1256.aux_eq_lem_12077 (fun _ _ e => congrArg f e) fun _ _ e => hf e)
private theorem aux_lem_24419 [NeZero q] (hq : 2 ≤ q) : aux_decl_311 W l q l₁ l₂ =
    ![aux_sym_5829 W l (aux_sym_1256.aux_sym_271 q l₁), aux_sym_5829 W l (aux_sym_1256.aux_sym_271 q l₁ + aux_sym_1256.aux_sym_271 q l₂), aux_sym_5829 W l (aux_sym_1256.aux_sym_271 q l₂)] := by
  simp only [aux_decl_311, aux_eq_lem_16385 hq, ← ZMod.val_add, aux_eq_lem_5146 W _ (ZMod.val_injective q)]
  rfl
private theorem aux_lem_11212 [NeZero q] (hq : 2 ≤ q) :
    nnrealDef_88 W l q l₁ l₂ = aux_sym_5829 W (3 / 2 * l) (aux_sym_1256.aux_sym_352 (aux_sym_1256.aux_sym_271 q l₁) (aux_sym_1256.aux_sym_271 q l₂)) := by
  rw [nnrealDef_88, aux_eq_lem_16385 hq, aux_eq_lem_16385 hq]
  exact aux_eq_lem_5146 W (aux_sym_1256.aux_sym_352 (aux_sym_1256.aux_sym_271 q l₁) (aux_sym_1256.aux_sym_271 q l₂)) ((ZMod.val_injective q).prodMap (ZMod.val_injective q))
end AuxNs5963

theorem log_eq_of_nnreal_lem_2 {K : Type} [Field K] (W : AuxStruct53 K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (h : l₁ ≠ l₂) :
    aux_sym_10020.aux_sym_2804 (nnrealDef_88 W l q l₁ l₂) ^ 2 = 9 / 2 * (l ^ 2 * Real.log q) ∧
    ∀ v, aux_sym_10020.aux_sym_2804 (aux_decl_311 W l q l₁ l₂ v) ^ 2 = l ^ 2 * Real.log q ∧
      aux_sym_10020.aux_sym_6129 (aux_decl_311 W l q l₁ l₂ v) (nnrealDef_88 W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  have aux_sym_4795 := aux_lem_33406 hq h
  have nested : ∀ {Z : aux_sym_1797 → ZMod q}, AuxNs2909 Z → aux_sym_1256.auxDef_10189 Z (aux_sym_1256.aux_sym_352 (aux_sym_1256.aux_sym_271 q l₁) (aux_sym_1256.aux_sym_271 q l₂)) →
      aux_sym_10020.aux_sym_2804 (aux_sym_5829 W l Z) ^ 2 = l ^ 2 * Real.log q ∧
        aux_sym_10020.aux_sym_6129 (aux_sym_5829 W l Z) (nnrealDef_88 W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := fun aux_sym_5944 fn => by
    rw [aux_lem_11212 W hq, aux_sym_10020.aux_sym_876, eq_of_nnreal_lem_520 W _ _ aux_sym_4795.1 fn, aux_sym_5944.H, ZMod.card]
    exact ⟨AuxNs2364.log_eq_lem_4 W l aux_sym_5944, by push_cast; ring⟩
  refine ⟨?_, fun v => ?_⟩
  · rw [aux_lem_11212 W hq, eq_of_nnreal_lem_545 W _ aux_sym_4795.1, aux_sym_4795.H, Fintype.card_prod, ZMod.card, Nat.cast_mul,
      Real.log_mul (NeZero.ne _) (NeZero.ne _)]
    push_cast
    ring
  · rw [aux_lem_24419 W hq]
    fin_cases v
    · exact nested (aux_sym_1256.aux_sym_3104.1 aux_sym_4795).1 fun _ _ e => congrArg Prod.fst e
    · exact nested (AuxNs2364.aux_lem_3356 aux_sym_4795) fun _ _ e => congrArg (fun a => a.1 + a.2) e
    · exact nested (aux_sym_1256.aux_sym_3104.1 aux_sym_4795).2.1 fun _ _ e => congrArg Prod.snd e
theorem dist_log_le_of_nnreal_lem {K : Type} [Field K] (W : AuxStruct53 K) {l : ℝ≥0} {q l₁ l₂ ρ : ℕ} (hq : 2 ≤ q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) (v : Fin 3) :
    dist (aux_sym_267 ρ (aux_decl_311 W l q l₁ l₂ v)) (aux_decl_311 W l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ := by
  have loc : Loc (auxDef_12153 q l₁ l₂ v) := ⟨_, aux_lem_2400 v⟩
  rw [← ((log_eq_of_nnreal_lem_2 W l hq h).2 v).1, aux_lem_31703, eq_of_nnreal_lem_545 _ _ loc, dist_comm]
  exact dist_le_of_nnreal_lem_46 _ l loc hρ
theorem log_le_of_nnreal_lem_9 {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2] (W : AuxStruct53 K) (l : ℝ≥0)
    {q l₁ l₂ : ℕ} (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂) (s : OnePoint K) :
    aux_sym_10020.aux_sym_2804 (aux_decl_254 2 (aux_sym_5246 K) (aux_decl_311 W l q l₁ l₂) s) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  rw [aux_lem_24419 W (by omega), AuxNs2364.aux_eq_lem_14086 2 W.mass]
  exact AuxNs2364.log_le_of_zmod_lem_5 W l (by omega) ho (aux_lem_33406 (by omega) h)
theorem log_le_of_nnreal_lem_10 {A : aux_sym_279} {d : AuxNs273 A} {C} (hA : d.aux_decl_646 C) (l : ℝ≥0) {q l₁ l₂ ρ : ℕ} (hq : 3 ≤ q)
    (ho : Odd q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) :
    aux_sym_10020.aux_sym_2804 (auxDef_205 A.mass (aux_sym_5246 ℚ) (fun v => aux_sym_267 ρ (aux_decl_311 A.toAuxStruct53 l q l₁ l₂ v)) (0, 1)) ≤
      √(9 / 2 * (l ^ 2 * Real.log q)) + 3 * (2 + 2 * (l ^ 2 * Real.log q) / ρ) := by
  let P : Nat.Primes := ⟨2, Nat.prime_two⟩
  have red := zmod_le_lem_31 hA (y := fun v => aux_sym_267 ρ (aux_decl_311 A.toAuxStruct53 l q l₁ l₂ v))
    (fun v => aux_lem_31703 A.toAuxStruct53 v ▸ aux_lem_17047 hA ⟨_, aux_lem_2400 v⟩) (fun v => aux_lem_5621 ρ _) P
  simp only [aux_eq_lem_10351, aux_eq_lem_13001] at red
  have aux_sym_3679 := (dist_sum_le_lem_23 (A.res P).mass P aux_injective_lem_281 (fun v => aux_sym_267 ρ (aux_decl_311 (A.res P) l q l₁ l₂ v))
    (aux_decl_311 (A.res P) l q l₁ l₂) (0 : aux_sym_7243 P)).1.trans
    (Finset.sum_le_card_nsmul _ _ _ fun v _ => dist_log_le_of_nnreal_lem (A.res P) (by omega) h hρ v)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at aux_sym_3679
  have h_step_33378 := Real.le_sqrt_of_sq_le (log_le_of_nnreal_lem_9 (K := AlgebraicClosure (ZMod 2)) (A.res P) l hq ho h (0 : aux_sym_7243 P))
  exact red.trans ((dist_triangle _ _ 0).trans ((add_le_add aux_sym_3679 h_step_33378).trans_eq (add_comm _ _)))

end aux_sym_4249.AuxNs1028
