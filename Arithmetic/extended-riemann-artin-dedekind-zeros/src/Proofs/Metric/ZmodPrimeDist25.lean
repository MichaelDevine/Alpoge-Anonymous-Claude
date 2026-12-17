module

public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.ZMod.ZmodNnreal12
public import Proofs.ZMod.ZmodPrimeNnreal23
public import Proofs.ZMod.ZmodPrimeNnrealLe6
public import Proofs.Measure.MeasurableZmodPrimeLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829


variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}

open Classical in
theorem zmod_finset_of_nnreal_lem_3 (S : aux_sym_10109 D) (hW : aux_sym_9833.auxDef_5356) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p) {𝔅 : Type}
    [Fintype 𝔅] [DecidableEq 𝔅] {Z : aux_sym_1797 → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) {a : ℝ≥0} (ha : 0 < a)
    (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, aux_sym_9833.AuxNs5949 n (b β)) (hc : ∀ β, aux_sym_9833.AuxNs5949 n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ aux_decl_165 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (s : ℤ) :
    aux_sym_312 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
        (fun v => aux_sym_4518 Finset.univ fun β => zmodDef_34 S n (a • nnrealDef_146 r (b β) (c β)) (fun ω => Z ω β) (zmodDef_279 v))
        (OnePoint.some (s : ZMod p)) =
      aux_sym_4518 Finset.univ fun β => zmodDef_34 S n ((3 * a) • nnrealDef_140 r a (b β) (c β)) (fun ω => Z ω β) s := by
  haveI : Fact (1 < p) := ⟨by omega⟩
  have h1 : zmodDef_279 (OnePoint.some (1 : ZMod p)) = 1 := by
    show (((1 : ZMod p).val : ℕ) : ℤ) = 1
    rw [ZMod.val_one]
    rfl
  have h2 : zmodDef_279 (OnePoint.some (2 : ZMod p)) = 2 := by
    have : (2 : ZMod p).val = 2 := by
      rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    show (((2 : ZMod p).val : ℕ) : ℤ) = 2
    rw [this]
    rfl
  have h3 : zmodDef_279 (OnePoint.some (3 : ZMod p)) = 3 := by
    have : (3 : ZMod p).val = 3 := by
      rw [show (3 : ZMod p) = ((3 : ℕ) : ZMod p) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    show (((3 : ZMod p).val : ℕ) : ℤ) = 3
    rw [this]
    rfl
  have hK : ∀ β i j μ, nnrealDef_146 r (b β) (c β) i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ :=
    fun _ _ _ _ => rfl
  have h_step_7753 : ∀ β i j μ, nnrealDef_140 r a (b β) (c β) i j μ =
      c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * aux_sym_7793 r i).toNNReal * b β j μ := fun _ _ _ _ => rfl
  have hN : aux_sym_2804 (aux_sym_312 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => aux_sym_4518 Finset.univ fun β => zmodDef_34 S n (a • nnrealDef_146 r (b β) (c β)) (fun ω => Z ω β) (zmodDef_279 v))
      (OnePoint.some (s : ZMod p))) ^ 2 ≤ ∑ β, aux_sym_2804 (zmodDef_34 S n ((3 * a) • nnrealDef_140 r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 :=
    AuxNs1474.zmod_finset_le_of_nnreal_lem S hW hn hp hrp aux_sym_5944 ha b c hb hc hb01 hbs hcb (fun β => nnrealDef_146 r (b β) (c β))
      (fun β => nnrealDef_140 r a (b β) (c β)) hK h_step_7753 zmodDef_279 h1 h2 h3 s
  have hP : ∀ β, aux_sym_2804 (zmodDef_34 S n ((3 * a) • nnrealDef_140 r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ aux_sym_6129 (aux_sym_312 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => aux_sym_4518 Finset.univ fun β => zmodDef_34 S n (a • nnrealDef_146 r (b β) (c β)) (fun ω => Z ω β) (zmodDef_279 v))
      (OnePoint.some (s : ZMod p))) (zmodDef_34 S n ((3 * a) • nnrealDef_140 r a (b β) (c β)) (fun ω => Z ω β) s) := fun β =>
    AuxNs1474.zmod_finset_le_of_nnreal_lem_2 S hW hn hp hrp aux_sym_5944 ha b c hb hc hb01 hbs hcb (fun β => nnrealDef_146 r (b β) (c β))
      (fun β => nnrealDef_140 r a (b β) (c β)) hK h_step_7753 zmodDef_279 h1 h2 h3 s β
  have hB : aux_sym_2804 (aux_sym_4518 Finset.univ fun β => zmodDef_34 S n ((3 * a) • nnrealDef_140 r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ ∑ β, aux_sym_2804 (zmodDef_34 S n ((3 * a) • nnrealDef_140 r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 :=
    AuxNs1474.finset_sum_le_of_zmod_lem_2 S hW hn hp hrp aux_sym_5944 ha b c hb hc hb01 hbs hcb (fun β => nnrealDef_146 r (b β) (c β))
      (fun β => nnrealDef_140 r a (b β) (c β)) hK h_step_7753 s
  have hI : ∑ β, aux_sym_6129 (aux_sym_312 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => aux_sym_4518 Finset.univ fun β => zmodDef_34 S n (a • nnrealDef_146 r (b β) (c β)) (fun ω => Z ω β) (zmodDef_279 v))
      (OnePoint.some (s : ZMod p))) (zmodDef_34 S n ((3 * a) • nnrealDef_140 r a (b β) (c β)) (fun ω => Z ω β) s) ≤ aux_sym_6129 (aux_sym_312 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => aux_sym_4518 Finset.univ fun β => zmodDef_34 S n (a • nnrealDef_146 r (b β) (c β)) (fun ω => Z ω β) (zmodDef_279 v))
      (OnePoint.some (s : ZMod p))) (aux_sym_4518 Finset.univ fun β => zmodDef_34 S n ((3 * a) • nnrealDef_140 r a (b β) (c β)) (fun ω => Z ω β) s) :=
    aux_sym_4249.aux_sym_1256.sum_lem_175 _ Finset.univ _
  have hS : ∑ β, aux_sym_2804 (zmodDef_34 S n ((3 * a) • nnrealDef_140 r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ aux_sym_6129 (aux_sym_312 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => aux_sym_4518 Finset.univ fun β => zmodDef_34 S n (a • nnrealDef_146 r (b β) (c β)) (fun ω => Z ω β) (zmodDef_279 v))
      (OnePoint.some (s : ZMod p))) (aux_sym_4518 Finset.univ fun β => zmodDef_34 S n ((3 * a) • nnrealDef_140 r a (b β) (c β)) (fun ω => Z ω β) s) :=
    (Finset.sum_le_sum fun β _ => hP β).trans hI
  have hd : dist (aux_sym_312 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => aux_sym_4518 Finset.univ fun β => zmodDef_34 S n (a • nnrealDef_146 r (b β) (c β)) (fun ω => Z ω β) (zmodDef_279 v))
      (OnePoint.some (s : ZMod p))) (aux_sym_4518 Finset.univ fun β => zmodDef_34 S n ((3 * a) • nnrealDef_140 r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ 0 := by
    rw [aux_sym_10020.dist_lem]
    linarith
  have h0 : dist (aux_sym_312 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => aux_sym_4518 Finset.univ fun β => zmodDef_34 S n (a • nnrealDef_146 r (b β) (c β)) (fun ω => Z ω β) (zmodDef_279 v))
      (OnePoint.some (s : ZMod p))) (aux_sym_4518 Finset.univ fun β => zmodDef_34 S n ((3 * a) • nnrealDef_140 r a (b β) (c β)) (fun ω => Z ω β) s) = 0 :=
    le_antisymm (by nlinarith [dist_nonneg (x := aux_sym_312 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} (fun v => aux_sym_4518 Finset.univ fun β => zmodDef_34 S n (a • nnrealDef_146 r (b β) (c β)) (fun ω => Z ω β) (zmodDef_279 v)) (OnePoint.some (s : ZMod p))) (y := aux_sym_4518 Finset.univ fun β => zmodDef_34 S n ((3 * a) • nnrealDef_140 r a (b β) (c β)) (fun ω => Z ω β) s)]) dist_nonneg
  exact dist_eq_zero.mp h0

end aux_sym_10207.AuxNs214
