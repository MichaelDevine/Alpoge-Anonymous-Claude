module

public import Proofs.Measure.MeasureIntegrableIntegralLe30
public import Proofs.Measure.MeasurePrimeFilterDefs2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs2512
open AuxStruct26 AuxStruct26.Sub

section Closed
variable {T : aux_sym_223} {ρ : Type} [Fintype ρ]

theorem aux_mem_lem_2031 (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) : U.aux_sym_139 v ∈ T.C ρ := T.matrix_fld_28 _ U h

theorem aux_mem_lem_2553 : T.o ∈ T.C Unit := by
  have h : T.o.pow Unit ∈ T.C Unit := aux_sym_223.aux_mem_lem_2553
  rwa [aux_eq_lem_16223] at h

theorem aux_eq_lem_12808 (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) :
    T.aux_sym_9569 t (U.aux_sym_139 v) = (T.aux_sym_9569 t U).aux_sym_139 v := aux_sym_223.aux_sym_10593 t _ h

theorem aux_lem_2163 {P P' V : T.Sub ρ} (hP : T.AuxNs94 P) (hP' : T.AuxNs94 P') (hV : V ∈ T.C ρ) (hVo : V ≤ T.o.pow ρ)
    {φ ϑ : ℝ} (hφ : 0 ≤ φ) (aux_sym_4395 : 0 ≤ ϑ) : T.rel P' (T.aux_sym_3054 ϑ (P ⊔ V)) =
      T.rel (T.aux_sym_9569 φ P') (P ⊔ (T.aux_sym_9569 φ V ⊔ T.aux_sym_9569 (φ + ϑ) (T.o.pow ρ))) := by
  have ho : T.o.pow ρ ∈ T.C ρ := aux_sym_223.aux_mem_lem_2553
  have h_step_28623 := T.aux_sym_7336 ϑ _ ho
  have h_step_9001 : P ⊔ V ∈ T.C ρ := (T.C ρ).sup_mem hP.1 hV
  have hX : T.aux_sym_9569 φ V ⊔ T.aux_sym_9569 (φ + ϑ) (T.o.pow ρ) ≤ T.aux_sym_9569 φ (T.o.pow ρ) :=
    sup_le ((aux_sym_223.aux_sym_4375 φ hV ho).2 hVo) (aux_sym_223.aux_sym_9837 (by linarith) ho)
  have e : (P ⊔ (T.aux_sym_9569 φ V ⊔ T.aux_sym_9569 (φ + ϑ) (T.o.pow ρ))) ⊓ T.aux_sym_9569 φ (T.o.pow ρ) = T.aux_sym_9569 φ (T.aux_sym_3054 ϑ (P ⊔ V)) := by
    rw [sup_comm P, sup_inf_assoc_of_le _ hX, hP.2.2 φ hφ, aux_sym_223.aux_sym_3054, aux_sym_223.aux_eq_lem_4766 φ h_step_9001 h_step_28623,
      aux_sym_223.aux_eq_lem_4766 φ hP.1 hV, aux_sym_223.aux_lem_19528 φ ϑ ho]
    ac_rfl
  have hle : T.aux_sym_9569 φ P' ≤ T.aux_sym_9569 φ (T.o.pow ρ) := (aux_sym_223.aux_sym_4375 φ hP'.1 ho).2 hP'.2.1
  have h_step_3053 : T.aux_sym_3054 ϑ (P ⊔ V) ∈ T.C ρ := (T.C ρ).sup_mem h_step_9001 h_step_28623
  rw [← aux_sym_223.aux_eq_lem_9031 φ hP'.1 h_step_3053, ← e]
  refine T.toAuxStruct318.aux_eq_lem_146 ?_
  rw [inf_comm _ (T.aux_sym_9569 φ (T.o.pow ρ)), ← inf_assoc, inf_eq_left.2 hle]

def low {n : ℕ} (P : T.Sub ρ) (V : Fin n → T.Sub ρ) (ϑ : ℝ) : T.Sub ρ :=
  (P ⊔ Finset.univ.sup fun i : Fin n => T.aux_sym_9569 (ϑ * ((i : ℕ) + 1)) (V i)) ⊔ T.aux_sym_9569 (ϑ * (n + 1)) (T.o.pow ρ)

theorem sum_le_lem_252 {n : ℕ} {P : ℕ → T.Sub ρ} {V : Fin n → T.Sub ρ} (hP : ∀ k, T.AuxNs94 (P k))
    (mono : ∀ i k, i ≤ k → k ≤ n → P i ≤ P k) (hV : ∀ i, V i ∈ T.C ρ) (h_step_38647 : ∀ i : Fin n, V i ≤ P (i + 1))
    {ϑ : ℝ} (aux_sym_4395 : 0 ≤ ϑ) {B : T.Sub ρ} (hB : ∀ k ≤ n, T.aux_sym_9569 (ϑ * k) (P k) ≤ B) :
    ∑ i : Fin n, T.rel (P (i + 1)) (T.aux_sym_3054 ϑ (P i ⊔ V i)) ≤ T.rel B (low (P 0) V ϑ) := by
  have ho : T.o.pow ρ ∈ T.C ρ := aux_sym_223.aux_mem_lem_2553
  have hVo : ∀ i, V i ≤ T.o.pow ρ := fun i => (h_step_38647 i).trans (hP _).2.1
  set N := low (P 0) V ϑ with hN
  let A : ℕ → T.Sub ρ := fun k => N ⊔ (Finset.range (k + 1)).sup fun i => T.aux_sym_9569 (ϑ * i) (P i)
  have hA : Monotone A := fun k k' h =>
    sup_le_sup_left (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))) N
  have up : ∀ i : Fin n, A i ≤ P i ⊔ (T.aux_sym_9569 (ϑ * ((i : ℕ) + 1)) (V i) ⊔
      T.aux_sym_9569 (ϑ * ((i : ℕ) + 1) + ϑ) (T.o.pow ρ)) := fun i => by
    have aux_sym_3399 : ∀ m : ℕ, (i : ℕ) < m → T.aux_sym_9569 (ϑ * (m + 1)) (T.o.pow ρ) ≤ T.aux_sym_9569 (ϑ * ((i : ℕ) + 1) + ϑ) (T.o.pow ρ) :=
      fun m hm => aux_sym_223.aux_sym_9837 (by
        have : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hm
        nlinarith) ho
    refine sup_le (sup_le (sup_le (le_sup_of_le_left (mono 0 i i.1.zero_le i.2.le)) (Finset.sup_le fun k _ => ?_))
      (le_sup_of_le_right (le_sup_of_le_right (aux_sym_3399 n i.2)))) (Finset.sup_le fun k hk => le_sup_of_le_left ?_)
    · rcases lt_trichotomy k i with h | rfl | h
      · exact le_sup_of_le_left ((T.aux_sym_2354 _ (by positivity) _ (hV k)).trans ((h_step_38647 k).trans (mono _ _ h i.2.le)))
      · exact le_sup_of_le_right le_sup_left
      · exact le_sup_of_le_right (le_sup_of_le_right (((aux_sym_223.aux_sym_4375 _ (hV k) ho).2 (hVo k)).trans (aux_sym_3399 k h)))
    · exact (T.aux_sym_2354 _ (by positivity) _ (hP k).1).trans
        (mono k i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) i.2.le)
  have term : ∀ i : Fin n, T.rel (P (i + 1)) (T.aux_sym_3054 ϑ (P i ⊔ V i)) ≤ T.rel (A (i + 1)) (A i) := fun i => by
    rw [aux_lem_2163 (hP i) (hP (i + 1)) (hV i) (hVo i) (φ := ϑ * ((i : ℕ) + 1)) (by positivity) aux_sym_4395]
    refine (T.toAuxStruct318.aux_le_lem_9646 _ (up i)).trans (T.toAuxStruct318.aux_le_lem_5168 (le_sup_of_le_right ?_) _)
    have h := Finset.le_sup (f := fun k : ℕ => T.aux_sym_9569 (ϑ * k) (P k)) (Finset.self_mem_range_succ (i + 1))
    simpa only [Nat.cast_add, Nat.cast_one] using h
  calc _ ≤ ∑ i : Fin n, T.rel (A (i + 1)) (A i) := Finset.sum_le_sum fun i _ => term i
    _ = T.rel (A n) (A 0) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => T.rel (A (i + 1)) (A i)), finset_sum_eq_lem_79 T.toAuxStruct318 hA]
    _ ≤ T.rel (N ⊔ B) N := (T.toAuxStruct318.aux_le_lem_9646 _ le_sup_left).trans <| T.toAuxStruct318.aux_le_lem_5168
      (sup_le_sup_left (Finset.sup_le fun k hk => hB k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) N) N
    _ = _ := T.toAuxStruct318.aux_eq_lem_3497 B N

theorem aux_le_lem_2350 {M : aux_sym_3844.{0} ℚ} (b : AuxNs3899 M T) (v : ρ → ℤ) (U : M.Sub Unit) :
    (b.aux_sym_2528 U).aux_sym_139 v ≤ b.aux_sym_2528 (U.aux_sym_139 fun j => (v j : ℚ)) := b.map (Matrix.of fun j _ => v j) U
end Closed

variable {Z : aux_sym_142} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.aux_sym_141 ℓ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]

theorem aux_eq_lem_6827 {s : aux_sym_10109 aux_sym_247 ρ κ} (hs : s.AuxNs91 aux_sym_1917.AuxNs392) : Z.J s = aux_sym_1282 s.v (fun i => Z.F (s.x i)) s.β :=
  (Z.rep.deg s hs).symm.trans (aux_eq_lem_11755 Z.F s)

include hℓ in
theorem aux_lem_32668 {s : aux_sym_10109 aux_sym_247 ρ κ} (hs : s.AuxNs91 aux_sym_1917.AuxNs392) : ∃ B : D.R.T.Sub ρ,
    (∀ a, D.R.T.aux_sym_9569 (-a) (D.aux_sym_6286.aux_sym_2528 (aux_sym_8456 s.v (fun i => Z.F (s.x i)) s.β a)) ≤ B) ∧
    D.R.T.rel B (aux_decl_369 s.v fun i => D.R.T.aux_sym_9569 (-s.β i) (D.R.U (s.x i))) = ENNReal.ofReal (Z.J s - Z.Δ ℓ s) := by
  have aux_sym_6589 : matrixDef_298 s.v := hs.2
  have hrk : (fun a => D.R.T.aux_sym_332 (D.aux_sym_6286.aux_sym_2528 (aux_sym_8456 s.v (fun i => Z.F (s.x i)) s.β a)) -
      if a < 0 then (Fintype.card ρ : ℝ) else 0) = matrixCardDef_6 s.v (fun i => Z.F (s.x i)) s.β :=
    funext fun a => by rw [aux_lt_lem_835, (D.aux_sym_6286.pure _).2]
  obtain ⟨B, h_step_27164, hB, hvol⟩ := aux_sym_223.integral_card_lt_of_integrable_lem
    (A := fun a => D.aux_sym_6286.aux_sym_2528 (aux_sym_8456 s.v (fun i => Z.F (s.x i)) s.β a)) (fun a => (D.aux_sym_6286.pure _).1)
    (fun _ _ h => D.aux_sym_6286.aux_sym_2528.monotone (aux_lem_28133 s.v (fun i => Z.F (s.x i)) s.β h))
    (by rw [hrk]; exact integrable_lem_32 Z.rep.mass aux_sym_6589 _ _)
  have aux_sym_10764 := fun a => hB.2.1 _ ⟨a, rfl⟩
  have h_step_47652 : ∀ i, D.R.U (s.x i) ∈ D.R.T.L Unit := fun i => D.R.aux_mem_lem_628 (hs.1 i)
  have hn := D.R.T.toAuxStruct262.aux_lem_4523 (of_matrix_lem_78 aux_sym_6589) fun i => aux_sym_223.aux_mem_lem_1060 (-s.β i) (h_step_47652 i)
  have hle : (aux_decl_369 s.v fun i => D.R.T.aux_sym_9569 (-s.β i) (D.R.U (s.x i))) ≤ B := aux_le_lem fun i => by
    have hU := D.R.T.fld_1412 _ (h_step_47652 i)
    have hsup := D.R.aux_lem_27219 aux_sym_10855 (Z.model.of_prime_lem_7 hℓ).aux_sym_8186 (Z.of_prime_lem_61 hℓ D.R) (hs.1 i)
    have hB' := D.R.T.aux_sym_7336 (s.β i) _ hB.1
    have h₁ : D.R.U (s.x i) ≤ D.R.U (s.x i) ⊓ (D.R.T.aux_sym_9569 (s.β i) B).aux_sym_254 (Matrix.of fun j _ => s.v j i) := by
      refine hsup.2.2 _ (D.R.T.aux_sym_1331 _ _ hU _ hB') ?_
      rintro _ ⟨a, rfl⟩
      refine le_inf (hsup.2.1 _ ⟨a, rfl⟩) (iff_of_matrix_lem_7.1 ?_)
      have hb := (D.aux_sym_6286.pure ((Z.F (s.x i)).step a)).1.1
      have hS := (D.aux_sym_6286.pure (aux_sym_8456 s.v (fun i => Z.F (s.x i)) s.β (a + s.β i))).1.1
      have h₂ : (D.aux_sym_6286.aux_sym_2528 ((Z.F (s.x i)).step a)).aux_sym_139 (fun j => s.v j i) ≤
          D.aux_sym_6286.aux_sym_2528 (aux_sym_8456 s.v (fun i => Z.F (s.x i)) s.β (a + s.β i)) := by
        refine (aux_le_lem_2350 D.aux_sym_6286 _ _).trans (D.aux_sym_6286.aux_sym_2528.monotone ?_)
        simpa only [add_sub_cancel_right] using le_of_matrix_lem_31 s.v (fun i => Z.F (s.x i)) s.β (a + s.β i) i
      calc aux_sym_139 (fun j => s.v j i) (D.R.T.aux_sym_9569 (-a) (D.R.aux_sym_7026 (s.x i) a))
          = D.R.T.aux_sym_9569 (-a) ((D.aux_sym_6286.aux_sym_2528 ((Z.F (s.x i)).step a)).aux_sym_139 fun j => s.v j i) := by
            rw [aux_eq_lem_12808 _ _ hb, D.fld_2462 _ _ (hs.1 i)]
        _ ≤ D.R.T.aux_sym_9569 (-a) (D.aux_sym_6286.aux_sym_2528 (aux_sym_8456 s.v (fun i => Z.F (s.x i)) s.β (a + s.β i))) :=
            (aux_sym_223.aux_sym_4375 _ (aux_mem_lem_2031 _ hb) hS).2 h₂
        _ = D.R.T.aux_sym_9569 (s.β i) (D.R.T.aux_sym_9569 (-(a + s.β i)) _) := by
            rw [← aux_sym_223.aux_lem_19528 _ _ hS]
            congr 1
            ring
        _ ≤ _ := (aux_sym_223.aux_sym_4375 _ (D.R.T.aux_sym_7336 _ _ hS) hB.1).2 (aux_sym_10764 _)
    have h₃ : (D.R.U (s.x i)).aux_sym_139 (fun j => s.v j i) ≤ D.R.T.aux_sym_9569 (s.β i) B := iff_of_matrix_lem_7.2 (h₁.trans inf_le_right)
    rw [← aux_eq_lem_12808 _ _ hU]
    refine ((aux_sym_223.aux_sym_4375 _ (aux_mem_lem_2031 _ hU) hB').2 h₃).trans_eq ?_
    rw [← aux_sym_223.aux_lem_19528 _ _ hB.1, neg_add_cancel, aux_sym_223.aux_eq_lem_845 hB.1]
  refine ⟨B, aux_sym_10764, ?_⟩
  have hidx := aux_sym_223.aux_eq_lem_10697 h_step_27164 hn
  rw [aux_sym_223.aux_sym_204, D.R.T.aux_sym_7315 hle, ENNReal.toReal_zero, sub_zero, D.R.value s hs, hvol, hrk, ← aux_sym_1282,
    ← aux_eq_lem_6827 hs] at hidx
  have hfin := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨(D.R.T.fin B h_step_27164).1, (D.R.T.fin _ hn).2⟩) (D.R.T.toAuxStruct318.aux_le_lem_7259 _ _ _)
  rw [← hidx, ENNReal.ofReal_toReal hfin]

end AuxNs2512
end aux_sym_4249
