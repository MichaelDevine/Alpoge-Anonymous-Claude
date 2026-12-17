module

public import Proofs.Measure.MeasureGaloisNumberField163
public import Proofs.ZMod.AlgHomZmodNnreal2
import Proofs.Measure.MeasurableMatrixZmod
import Proofs.Matrix.MatrixDetFinsetMem
import Proofs.ZMod.ZmodPrimeNnrealEq11
import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_10207.AuxNs214.AuxNs6437
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_10207.AuxNs214

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem finset_of_alg_hom_zmod_lem_2 (w : AuxNs1686 L) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} (hn : 1 ≤ n)
    (hrp : r < (P : ℕ)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (hE : AuxNs2909 (fun o i => E i o))
    {a : ℝ≥0} (ha : 0 < a) (b c : κ → ℕ → ℝ → ℝ≥0) (hb : ∀ β, AuxNs5949 n (b β)) (hc : ∀ β, AuxNs5949 n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ) ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F)
    (hz : ∀ v : Fin 3, z ((((v.val + 1 : ℕ) : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) =
      algHomZmodNnrealDef w P n (fun β i => (a • nnrealDef_146 r (b β) (c β)) i)
        (fun _ => (((v.val + 1 : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n))) E)
    (u : ZMod ((P : ℕ) ^ n)) :
    aux_sym_10283 (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((v.val + 1 : ℕ) : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) z
        (((u.val : ℕ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) =
      algHomZmodNnrealDef w P n (fun β i => ((3 * a) • nnrealDef_140 r a (b β) (c β)) i) (fun _ => u) E := by
  classical
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h_step_47183 : ∀ (s : ZMod ((P : ℕ) ^ n)) (V : Fin (r + 1) → ZMod ((P : ℕ) ^ n)),
      aux_sym_10207.AuxNs829.aux_sym_8814 (-s) (aux_sym_10207.AuxNs829.aux_sym_8814 s V) = V := by
    intro s V
    simp only [aux_sym_10207.AuxNs829.aux_sym_8814]
    rw [Matrix.mulVec_mulVec, aux_sym_10207.AuxNs829.aux_eq_lem_11843, neg_add_cancel, aux_sym_10207.AuxNs829.aux_eq_lem_9915, Matrix.one_mulVec]
  have h_step_34368 : ∀ (s : ZMod ((P : ℕ) ^ n)) (V : Fin (r + 1) → ZMod ((P : ℕ) ^ n)),
      aux_sym_10207.AuxNs829.aux_sym_8814 s (aux_sym_10207.AuxNs829.aux_sym_8814 (-s) V) = V := by
    intro s V
    have := h_step_47183 (-s) V
    rwa [neg_neg] at this
  let eT : ZMod ((P : ℕ) ^ n) → (((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      ((κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) → ZMod ((P : ℕ) ^ n))) := fun s =>
    { toFun := fun f x => aux_sym_10207.AuxNs829.aux_sym_8814 s (fun i => f ((x.1.1, i), x.1.2)) x.2
      invFun := fun g ν => aux_sym_10207.AuxNs829.aux_sym_8814 (-s) (fun i => g ((ν.1.1, ν.2), i)) ν.1.2
      left_inv := fun f => funext fun ν => congrFun (h_step_47183 s (fun i => f ((ν.1.1, i), ν.2))) ν.1.2
      right_inv := fun g => funext fun x => congrFun (h_step_34368 s (fun i => g ((x.1.1, x.1.2), i))) x.2 }
  let eZ : ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      (κ × (L ≃ₐ[ℚ] L) → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f β i => f ((β.1, i), β.2)
      invFun := fun g ν => g (ν.1.1, ν.2) ν.1.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let h_step_26797 : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) ≃ (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) :=
    { toFun := fun ν => ((ν.1.1, ν.2), ν.1.2)
      invFun := fun x => ((x.1.1, x.2), x.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have aux_sym_5944 : AuxNs2909 (fun ω (β : κ × (L ≃ₐ[ℚ] L)) (i : Fin (r + 1)) => E ((β.1, i), β.2) ω) :=
    aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 hE eZ
  have aux_sym_8919 : ∀ (T : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (_ : ∀ β i, AuxNs5949 n (T β i)) (s : ZMod ((P : ℕ) ^ n)),
      algHomZmodNnrealDef w P n T (fun _ => s) E =
        w.aux_sym_345.aux_decl_413 P n (fun x : (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) => T x.1.1 x.2)
          (fun x ω => aux_sym_10207.AuxNs829.aux_sym_8814 s (fun i => E ((x.1.1, i), x.1.2) ω) x.2) := by
    intro T hT s
    have hU : AuxNs2909 fun ω (x : (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1)) =>
        aux_sym_10207.AuxNs829.aux_sym_8814 s (fun i => E ((x.1.1, i), x.1.2) ω) x.2 := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 hE (eT s)
    rw [← aux_sym_9833.AuxNs1686.eq_of_zmod_nnreal_lem_17 w.aux_sym_345 P n h_step_26797 (a := fun x : (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) => T x.1.1 x.2)
      (fun x => hT _ _) (E := fun x ω => aux_sym_10207.AuxNs829.aux_sym_8814 s (fun i => E ((x.1.1, i), x.1.2) ω) x.2) hU]
    rfl
  have hK1 : ∀ β i, AuxNs5949 n ((a • nnrealDef_146 r (b β) (c β)) i) := fun β i =>
    aux_sym_10207.AuxNs214.MeasurableMatrixNs.of_nnreal_lem_409 a (hb β) (hc β) i
  have hK2 : ∀ β i, AuxNs5949 n (((3 * a) • nnrealDef_140 r a (b β) (c β)) i) := fun β i =>
    aux_sym_10207.AuxNs214.MeasurableMatrixNs.of_nnreal_lem_380 ha (hb β) (hc β) (hb01 β) (fun j μ h => (hbs β j μ h).2) i
  have key := zmod_finset_of_nnreal_lem_4 w.aux_sym_345 P h7 hn hrp aux_sym_5944 ha (fun β => b β.1) (fun β => c β.1) (fun β => hb β.1)
    (fun β => hc β.1) (fun β => hb01 β.1) (fun β => hbs β.1) (fun β => hcb β.1) z
    (fun v => (hz v).trans (aux_sym_8919 _ hK1 _)) ((u.val : ℕ) : ℤ)
  have e1 : ((((u.val : ℕ) : ℤ) : aux_sym_7243 P)) = ((u.val : ℕ) : aux_sym_7243 P) := Int.cast_natCast _
  have e2 : ((((u.val : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n)) = u := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [e1, e2] at key
  rw [aux_sym_8919 _ hK2 u]
  exact key

end aux_sym_10207.AuxNs214.AuxNs6437
