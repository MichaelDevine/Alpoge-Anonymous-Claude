module

public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Measure.MeasureZmodPrimeDefs22
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasurableMeasureZmod16
public import Proofs.Measure.MeasureZmodDist35
public import Proofs.Measure.MeasureZmodNnrealEq
public import Proofs.Measure.MeasurableMeasurePrime6
public import Proofs.Measure.MeasurableMeasureIntegral104
public import Proofs.Matrix.MatrixDetFinsetMem
public import Proofs.Prime.PrimeNnrealEq3
public import Proofs.Measure.MeasurableMeasureIntegrableMem2
public import Proofs.Matrix.MatrixDetZmodEq22
public import Proofs.General.Nnreal44
public import Proofs.Measure.MeasurableMatrixZmod

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs1474

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}

open Classical in
theorem zmod_finset_le_of_nnreal_lem_2 (S : aux_sym_10109 D) (hW : aux_sym_9833.auxDef_5356) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p)
    {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : aux_sym_1797 → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) {a : ℝ≥0}
    (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, aux_sym_9833.AuxNs5949 n (b β)) (hc : ∀ β, aux_sym_9833.AuxNs5949 n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ aux_decl_165 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (K aux_sym_7733 : 𝔅 → aux_decl_584 r)
    (hK : ∀ β i j μ, K β i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ)
    (h_step_7753 : ∀ β i j μ, aux_sym_7733 β i j μ = c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * aux_sym_7793 r i).toNNReal * b β j μ)
    (ν : OnePoint (ZMod p) → ℤ) (h_step_31800 : ν (OnePoint.some 1) = 1) (h_step_38248 : ν (OnePoint.some 2) = 2)
    (h_step_12780 : ν (OnePoint.some 3) = 3) (s : ℤ) (β : 𝔅) :
    aux_sym_2804 (zmodDef_34 S n ((3 * a) • aux_sym_7733 β) (fun ω => Z ω β) s) ^ 2 ≤ aux_sym_6129 (aux_sym_312 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
            (fun v => aux_sym_4518 Finset.univ fun β => zmodDef_34 S n (a • K β) (fun ω => Z ω β) (ν v)) (OnePoint.some (s : ZMod p))) (zmodDef_34 S n ((3 * a) • aux_sym_7733 β) (fun ω => Z ω β) s) := by
  classical
  have aux_sym_5082 : K = fun β => nnrealDef_146 r (b β) (c β) :=
    funext fun β => funext fun i => funext fun j => funext fun μ => hK β i j μ
  have h_step_8973 : aux_sym_7733 = fun β => nnrealDef_140 r a (b β) (c β) :=
    funext fun β => funext fun i => funext fun j => funext fun μ => h_step_7753 β i j μ
  subst aux_sym_5082 h_step_8973
  obtain ⟨N, hN⟩ : ∃ N : Finset (OnePoint (ZMod p)), N = {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} :=
    ⟨_, rfl⟩
  rw [← hN]
  have h_step_2236 : ∀ β', auxDef_3059 n (a • nnrealDef_146 r (b β') (c β')) := fun β' =>
    aux_sym_10207.AuxNs214.MeasurableMatrixNs.of_nnreal_lem_409 a (hb β') (hc β')
  have hσ : auxDef_3059 n ((3 * a) • nnrealDef_140 r a (b β) (c β)) :=
    aux_sym_10207.AuxNs214.MeasurableMatrixNs.of_nnreal_lem_380 ha (hb β) (hc β) (hb01 β) fun j μ h => (hbs β j μ h).2
  have h_step_5365 : auxDef_13596 p ((3 * a) • nnrealDef_140 r a (b β) (c β)) :=
    AuxNs543.of_nnreal_lem_10 r ha (hb β) (hb01 β) (fun j μ h => (hbs β j μ h).2) (hcb β)
  have h_step_5989 : AuxNs2909 fun ω => Z ω β := AuxNs543.aux_lem_23252 aux_sym_5944 β
  have hlift : ∀ v : OnePoint (ZMod p), ∃ w : AuxNs269, w.aux_sym_205 p = v := by
    intro v
    induction v using OnePoint.rec with
    | infty => exact ⟨none, rfl⟩
    | coe k => exact ⟨some ((k.val : ℕ) : ℤ), by simp only [AuxNs269.aux_sym_205, Int.cast_natCast, ZMod.natCast_zmod_val]⟩
  choose lift hlift using hlift
  obtain ⟨ℓ, h_step_46911⟩ : ∃ ℓ : OnePoint (ZMod p) → AuxNs269, ℓ = fun v => if v ∈ N then some (ν v) else lift v :=
    ⟨_, rfl⟩
  obtain ⟨y, h_step_11123⟩ : ∃ y : OnePoint (ZMod p) → aux_decl_584 r,
      y = fun v => if v ∈ N then a • nnrealDef_146 r (b β) (c β) else 0 := ⟨_, rfl⟩
  obtain ⟨u, h_step_37092⟩ : ∃ u : OnePoint (ZMod p) → W.M.F, u = fun v => if v ∈ N then
      aux_sym_4518 (Finset.univ.erase β) (fun β' => zmodDef_34 S n (a • nnrealDef_146 r (b β') (c β')) (fun ω => Z ω β') (ν v))
      else aux_sym_4518 Finset.univ (fun β' => zmodDef_34 S n (a • nnrealDef_146 r (b β') (c β')) (fun ω => Z ω β') (ν v)) :=
    ⟨_, rfl⟩
  have hℓ : ∀ v, (ℓ v).aux_sym_205 p = v := by
    intro v
    rw [h_step_46911]
    dsimp only
    split_ifs with aux_sym_6589
    · rw [hN] at aux_sym_6589
      simp only [Finset.mem_insert, Finset.mem_singleton] at aux_sym_6589
      rcases aux_sym_6589 with rfl | rfl | rfl
      · rw [h_step_31800]; simp [AuxNs269.aux_sym_205]
      · rw [h_step_38248]; simp [AuxNs269.aux_sym_205]
      · rw [h_step_12780]; simp [AuxNs269.aux_sym_205]
    · exact hlift v
  have hy : ∀ v, auxDef_3059 n (y v) := by
    intro v
    rw [h_step_11123]
    dsimp only
    split_ifs
    · exact h_step_2236 β
    · exact AuxNs543.aux_lem_29351 n r
  have aux_sym_8175 : ∀ v, AuxNs3837 p (y v) := by
    intro v
    rw [h_step_11123]
    dsimp only
    split_ifs
    · exact AuxNs543.of_nnreal_lem_253 r a (b β) (c β)
    · exact AuxNs543.aux_lem_26294 r
  have aux_sym_3898 : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ aux_decl_165 p, (∃ i' l', ((3 * a) • nnrealDef_140 r a (b β) (c β)) i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + μ.toNNReal := by
    intro v i l μ _ _
    rw [h_step_11123]
    dsimp only
    split_ifs
    · exact AuxNs543.le_of_nnreal_lem_64 r a (hb01 β) (fun j μ h => (hbs β j μ h).2.1) i l μ
    · simp
  have hu : ∀ v, AuxNs3134 (u v) := by
    intro v
    rw [h_step_37092]
    dsimp only
    split_ifs
    · exact AuxNs543.of_zmod_finset_lem_23 S aux_sym_5944 _ h_step_2236 _ _
    · exact AuxNs543.of_zmod_finset_lem_23 S aux_sym_5944 _ h_step_2236 _ _
  have key := aux_sym_10207.AuxNs829.sum_le_of_zmod_finset_lem_11 S hW hn h_step_5989 hσ h_step_5365 N y (fun _ => (0 : aux_decl_584 r)) hy
    (fun _ => AuxNs543.aux_lem_29351 n r) (fun _ => AuxNs543.aux_lem_26294 r) aux_sym_3898 ℓ lift hℓ hlift
    (fun v _ => aux_sym_8175 v) u hu (some s)
  have h_step_55675 : (fun v => zmodDef_159 S n (y v) (fun ω => Z ω β) (ℓ v) ⊞₂
      zmodDef_159 S n ((fun _ => (0 : aux_decl_584 r)) v) (fun ω => Z ω β) (lift v) ⊞₂ u v) =
      fun v => aux_sym_4518 Finset.univ fun β' => zmodDef_34 S n (a • nnrealDef_146 r (b β') (c β')) (fun ω => Z ω β') (ν v) := by
    funext v
    rw [h_step_11123, h_step_46911, h_step_37092]
    dsimp only
    rw [AuxNs543.eq_zero_of_zmod_lem_18 S _ h_step_5989, aux_sym_4274]
    split_ifs with aux_sym_6589
    · exact (AuxNs543.finset_of_zmod_lem_10 S aux_sym_5944 _ h_step_2236 β (ν v)).symm
    · rw [AuxNs543.eq_zero_of_zmod_lem_18 S _ h_step_5989, aux_sym_3680]
  have aux_sym_8036 : ∀ x z : ℕ, x < p → z < p → x ≠ z → ((x : ℕ) : ZMod p) ≠ (z : ZMod p) := by
    intro x z hx hz hxz h
    rw [ZMod.natCast_eq_natCast_iff'] at h
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hz] at h
    exact hxz h
  have h3 : N.card = 3 := by
    rw [hN]
    refine Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩
    · intro h
      have := aux_sym_8036 1 2 (by omega) (by omega) (by omega)
      simp only [Nat.cast_one, Nat.cast_ofNat] at this
      exact this (OnePoint.coe_injective h)
    · intro h
      have := aux_sym_8036 1 3 (by omega) (by omega) (by omega)
      simp only [Nat.cast_one, Nat.cast_ofNat] at this
      exact this (OnePoint.coe_injective h)
    · intro h
      have := aux_sym_8036 2 3 (by omega) (by omega) (by omega)
      simp only [Nat.cast_ofNat] at this
      exact this (OnePoint.coe_injective h)
  have hsum : ∑ v ∈ N, (primeSumDef p n (y v) ((3 * a) • nnrealDef_140 r a (b β) (c β)) +
      primeDef_70 p n (0 : aux_decl_584 r) ((3 * a) • nnrealDef_140 r a (b β) (c β))) =
      3 * primeSumDef p n (a • nnrealDef_146 r (b β) (c β)) ((3 * a) • nnrealDef_140 r a (b β) (c β)) := by
    have hcg : ∀ v ∈ N, primeSumDef p n (y v) ((3 * a) • nnrealDef_140 r a (b β) (c β)) +
        primeDef_70 p n (0 : aux_decl_584 r) ((3 * a) • nnrealDef_140 r a (b β) (c β)) =
        primeSumDef p n (a • nnrealDef_146 r (b β) (c β)) ((3 * a) • nnrealDef_140 r a (b β) (c β)) := by
      intro v aux_sym_6589
      rw [h_step_11123]
      dsimp only
      rw [if_pos aux_sym_6589, AuxNs543.aux_eq_zero_lem_1805, add_zero]
    rw [Finset.sum_congr rfl hcg, Finset.sum_const, h3, nsmul_eq_mul]
    norm_num
  have hL : aux_sym_2804 (zmodDef_34 S n ((3 * a) • nnrealDef_140 r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 =
      ∑ v ∈ N, (primeSumDef p n (y v) ((3 * a) • nnrealDef_140 r a (b β) (c β)) +
        primeDef_70 p n (0 : aux_decl_584 r) ((3 * a) • nnrealDef_140 r a (b β) (c β))) -
        primeFinsetSumDef_8 p n ((3 * a) • nnrealDef_140 r a (b β) (c β)) := by
    rw [hsum, AuxNs543.of_nnreal_lem_464 ha (hb β) (hc β) (hb01 β) (hbs β)]
    rw [← aux_sym_10207.AuxNs829.aux_eq_lem_2989 S hσ hσ h_step_5989 (some s)]
    show _ = aux_sym_6129 (zmodDef_34 S n _ (fun ω => Z ω β) s) (zmodDef_34 S n _ (fun ω => Z ω β) s)
    unfold aux_sym_6129
    rw [dist_self]
    ring
  calc _ = _ := hL
    _ ≤ _ := key
    _ = _ := by rw [h_step_55675]; rfl

end aux_sym_10207.AuxNs214.AuxNs1474

