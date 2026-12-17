module

public import Proofs.Measure.MeasureIntegrableIntegralLe77
public import Proofs.Measure.MeasurePrimeFilterDefs6

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs2512
open AuxStruct26 AuxStruct26.Sub

section Closed
variable {T : aux_sym_223} {ρ : Type} [Fintype ρ]

theorem aux_mem_lem_2031 (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) : U.aux_sym_139 v ∈ T.C ρ :=
  T.matrix_fld_28 _ U h
theorem aux_mem_lem_2553 : T.o ∈ T.C Unit := by
  simpa only [aux_sym_223.aux_eq_lem_16223] using aux_sym_223.aux_mem_lem_2553 (T := T) (ι := Unit)
theorem aux_eq_lem_12808 (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) :
    T.aux_sym_9569 t (U.aux_sym_139 v) = (T.aux_sym_9569 t U).aux_sym_139 v :=
  aux_sym_223.aux_sym_10593 t _ h
theorem aux_lem_2163 {P P' V : T.Sub ρ} (hP : T.AuxNs94 P) (hP' : T.AuxNs94 P') (hV : V ∈ T.C ρ)
    (hVo : V ≤ T.o.pow ρ)
    {φ ϑ : ℝ} (hφ : 0 ≤ φ) (aux_sym_4395 : 0 ≤ ϑ) : T.rel P' (T.aux_sym_3054 ϑ (P ⊔ V)) =
      T.rel (T.aux_sym_9569 φ P') (P ⊔ (T.aux_sym_9569 φ V ⊔ T.aux_sym_9569 (φ + ϑ) (T.o.pow ρ))) := by
  have ho := aux_sym_223.aux_mem_lem_2553 (T := T) (ι := ρ)
  have h_step_9001 := (T.C ρ).sup_mem hP.1 hV
  rw [aux_sym_223.aux_sym_3054, ← aux_sym_223.aux_eq_lem_9031 φ hP'.1 ((T.C ρ).sup_mem h_step_9001 (T.aux_sym_7336 ϑ _ ho)),
    aux_sym_223.aux_eq_lem_4766 φ h_step_9001 (T.aux_sym_7336 ϑ _ ho), aux_sym_223.aux_eq_lem_4766 φ hP.1 hV, ← aux_sym_223.aux_lem_19528 φ ϑ ho,
    sup_assoc]
  refine T.aux_eq_lem_146 ?_
  rw [← hP.2.2 φ hφ, inf_comm P, inf_sup_assoc_of_le P (sup_le ((aux_sym_223.aux_sym_4375 φ hV ho).2 hVo)
    (aux_sym_223.aux_sym_9837 (by linarith) ho)), ← inf_assoc,
    inf_eq_left.2 ((aux_sym_223.aux_sym_4375 φ hP'.1 ho).2 hP'.2.1)]
def low {n : ℕ} (P : T.Sub ρ) (V : Fin n → T.Sub ρ) (ϑ : ℝ) : T.Sub ρ :=
  (P ⊔ Finset.univ.sup fun i : Fin n => T.aux_sym_9569 (ϑ * ((i : ℕ) + 1)) (V i)) ⊔
    T.aux_sym_9569 (ϑ * (n + 1)) (T.o.pow ρ)

theorem sum_le_lem_252 {n : ℕ} {P : ℕ → T.Sub ρ} {V : Fin n → T.Sub ρ} (hP : ∀ k, T.AuxNs94 (P k))
    (mono : ∀ i k, i ≤ k → k ≤ n → P i ≤ P k) (hV : ∀ i, V i ∈ T.C ρ)
    (h_step_38647 : ∀ i : Fin n, V i ≤ P (i + 1))
    {ϑ : ℝ} (aux_sym_4395 : 0 ≤ ϑ) {B : T.Sub ρ} (hB : ∀ k ≤ n, T.aux_sym_9569 (ϑ * k) (P k) ≤ B) :
    ∑ i : Fin n, T.rel (P (i + 1)) (T.aux_sym_3054 ϑ (P i ⊔ V i)) ≤ T.rel B (low (P 0) V ϑ) := by
  have ho := aux_sym_223.aux_mem_lem_2553 (T := T) (ι := ρ)
  obtain ⟨F, hF⟩ : ∃ F : ℕ → T.Sub ρ, F = fun k =>
      low (P 0) V ϑ ⊔ (Finset.range k).sup fun j => T.aux_sym_9569 (ϑ * ((j : ℝ) + 1)) (P (j + 1)) := ⟨_, rfl⟩
  have hFs : ∀ k, F (k + 1) = F k ⊔ T.aux_sym_9569 (ϑ * ((k : ℝ) + 1)) (P (k + 1)) := fun k => by
    simp only [hF, Finset.range_add_one, Finset.sup_insert]
    ac_rfl
  have hmono : Monotone F := monotone_nat_of_le_succ fun k => by rw [hFs]; exact le_sup_left
  have h0 : F 0 = low (P 0) V ϑ := by simp [hF]
  have hlast : F n ≤ B ⊔ low (P 0) V ϑ := by
    rw [hF]
    exact sup_le le_sup_right (Finset.sup_le fun j hj =>
      le_sup_of_le_left (by exact_mod_cast hB (j + 1) (Finset.mem_range.1 hj)))
  have h_step_12338 : ∀ i : Fin n, T.rel (P (i + 1)) (T.aux_sym_3054 ϑ (P i ⊔ V i)) ≤ T.rel (F (i + 1)) (F i) := by
    intro i
    have hi : (i : ℕ) < n := i.2
    have hφ : 0 ≤ ϑ * (((i : ℕ) : ℝ) + 1) := mul_nonneg aux_sym_4395 (by positivity)
    have aux_sym_7472 : (((i : ℕ) : ℝ) + 1) ≤ n := by exact_mod_cast hi
    rw [aux_lem_2163 (hP i) (hP (i + 1)) (hV i) ((h_step_38647 i).trans (hP _).2.1) hφ aux_sym_4395, hFs,
      sup_comm (F _), T.aux_eq_lem_15046]
    refine T.aux_le_lem_9646 _ ?_
    rw [hF]
    simp only [low]
    refine sup_le (sup_le (sup_le ?_ (Finset.sup_le fun j _ => ?_)) ?_)
      (Finset.sup_le fun j hj => ?_)
    · exact le_sup_of_le_left (mono 0 i (Nat.zero_le _) hi.le)
    · rcases lt_trichotomy (j : ℕ) i with h | h | h
      · refine le_sup_of_le_left ((T.aux_sym_2354 _ (mul_nonneg aux_sym_4395 (by positivity)) _ (hV j)).trans
          ((h_step_38647 j).trans (mono _ _ (by omega) hi.le)))
      · obtain rfl : j = i := Fin.ext h
        exact le_sup_of_le_right le_sup_left
      · have hji : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
        refine le_sup_of_le_right (le_sup_of_le_right
          (((aux_sym_223.aux_sym_4375 _ (hV j) ho).2 ((h_step_38647 j).trans (hP _).2.1)).trans
            (aux_sym_223.aux_sym_9837 ?_ ho)))
        nlinarith
    · exact le_sup_of_le_right (le_sup_of_le_right (aux_sym_223.aux_sym_9837 (by nlinarith) ho))
    · have hj' := Finset.mem_range.1 hj
      exact le_sup_of_le_left ((T.aux_sym_2354 _ (mul_nonneg aux_sym_4395 (by positivity)) _ (hP _).1).trans
        (mono _ _ (by omega) hi.le))
  refine (Finset.sum_le_sum fun i _ => h_step_12338 i).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => T.rel (F (i + 1)) (F i)) n, finset_sum_eq_lem_79 _ hmono n, h0,
    ← T.aux_eq_lem_15046 B]
  exact T.aux_le_lem_5168 hlast _
theorem aux_le_lem_2350 {M : aux_sym_3844.{0} ℚ} (b : AuxNs3899 M T) (v : ρ → ℤ) (U : M.Sub Unit) :
    (b.aux_sym_2528 U).aux_sym_139 v ≤ b.aux_sym_2528 (U.aux_sym_139 fun j => (v j : ℚ)) :=
  b.map (Matrix.of fun j _ => v j) U
end Closed

variable {Z : aux_sym_142} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.aux_sym_141 ℓ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ]

theorem aux_eq_lem_6827 {s : aux_sym_10109 aux_sym_247 ρ κ} (hs : s.AuxNs91 aux_sym_1917.AuxNs392) :
    Z.J s = aux_sym_1282 s.v (fun i => Z.F (s.x i)) s.β :=
  ((aux_eq_lem_11755 Z.F s).symm.trans (Z.rep.deg s hs)).symm
include hℓ in
theorem aux_lem_32668 {s : aux_sym_10109 aux_sym_247 ρ κ} (hs : s.AuxNs91 aux_sym_1917.AuxNs392) : ∃ B : D.R.T.Sub ρ,
    (∀ a, D.R.T.aux_sym_9569 (-a) (D.aux_sym_6286.aux_sym_2528 (aux_sym_8456 s.v (fun i => Z.F (s.x i)) s.β a)) ≤ B) ∧
    D.R.T.rel B (aux_decl_369 s.v fun i => D.R.T.aux_sym_9569 (-s.β i) (D.R.U (s.x i))) =
      ENNReal.ofReal (Z.J s - Z.Δ ℓ s) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ → D.R.T.Sub ρ,
      A = fun a => D.aux_sym_6286.aux_sym_2528 (aux_sym_8456 s.v (fun i => Z.F (s.x i)) s.β a) := ⟨_, rfl⟩
  have pure : ∀ a, D.R.T.AuxNs94 (A a) := fun a => by rw [hA]; exact (D.aux_sym_6286.pure _).1
  have anti : Antitone A := fun a a' h => by
    rw [hA]; exact D.aux_sym_6286.aux_sym_2528.monotone (aux_lem_28133 _ _ _ h)
  have rk : ∀ b, D.R.T.aux_sym_332 (A b) - (if b < 0 then (Fintype.card ρ : ℝ) else 0) =
      matrixCardDef_6 s.v (fun i => Z.F (s.x i)) s.β b := fun b => by
    rw [AuxNs2512.aux_lt_lem_835, hA, (D.aux_sym_6286.pure _).2]
  have int : Integrable fun b => D.R.T.aux_sym_332 (A b) - if b < 0 then (Fintype.card ρ : ℝ) else 0 := by
    simpa only [rk] using integrable_lem_32 Z.rep.mass hs.2 (fun i => Z.F (s.x i)) s.β
  obtain ⟨n, hn, sup, aux_sym_10069⟩ := aux_sym_223.integral_card_lt_of_integrable_lem pure anti int
  have aux_sym_10309 : n ∈ D.R.T.C ρ := D.R.T.fld_1412 ρ hn
  refine ⟨n, fun a => by simpa only [hA] using sup.2.1 _ ⟨a, rfl⟩, ?_⟩
  have hU : ∀ i, D.R.U (s.x i) ∈ D.R.T.C Unit := fun i => D.R.mem _ (hs.1 i)
  have le : aux_decl_369 s.v (fun i => D.R.T.aux_sym_9569 (-s.β i) (D.R.U (s.x i))) ≤ n := by
    refine aux_le_lem fun i => ?_
    have hx := hs.1 i
    have csup := D.R.aux_lem_27219 aux_sym_10855 (Z.model.of_prime_lem_7 hℓ).aux_sym_8186 (Z.of_prime_lem_61 hℓ D.R) hx
    have mem : ∀ b, D.R.aux_sym_7026 (s.x i) b ∈ D.R.T.C Unit := fun b => by
      rw [← D.fld_2462 _ b hx]
      exact (D.aux_sym_6286.pure _).1.1
    have hn' := D.R.T.aux_sym_7336 (s.β i) n aux_sym_10309
    have aux_sym_4613 : (D.R.U (s.x i)).aux_sym_139 (fun j => s.v j i) ≤ D.R.T.aux_sym_9569 (s.β i) n := by
      refine iff_of_matrix_lem_7.2 ((csup.2.2 _ (D.R.T.aux_sym_1331 _ _ (hU i) _ hn')
        (Set.forall_mem_range.2 fun b => le_inf (csup.2.1 _ ⟨b, rfl⟩) (iff_of_matrix_lem_7.1 ?_))).trans
          inf_le_right)
      change (D.R.T.aux_sym_9569 (-b) (D.R.aux_sym_7026 (s.x i) b)).aux_sym_139 (fun j => s.v j i) ≤ _
      have col : (D.R.aux_sym_7026 (s.x i) b).aux_sym_139 (fun j => s.v j i) ≤ A (b + s.β i) := by
        rw [← D.fld_2462 _ b hx, hA]
        refine (aux_le_lem_2350 D.aux_sym_6286 _ _).trans (D.aux_sym_6286.aux_sym_2528.monotone ?_)
        simpa only [add_sub_cancel_right] using
          le_of_matrix_lem_31 s.v (fun i => Z.F (s.x i)) s.β (b + s.β i) i
      rw [← aux_eq_lem_12808 (-b) _ (mem b)]
      refine ((aux_sym_223.aux_sym_4375 _ (aux_mem_lem_2031 _ (mem b)) (pure _).1).2 col).trans ?_
      rw [show -b = s.β i + -(b + s.β i) by ring, aux_sym_223.aux_lem_19528 _ _ (pure _).1]
      exact (aux_sym_223.aux_sym_4375 _ (D.R.T.aux_sym_7336 _ _ (pure _).1) aux_sym_10309).2 (sup.2.1 _ ⟨_, rfl⟩)
    have aux_sym_4232 := (aux_sym_223.aux_sym_4375 (-s.β i) (aux_mem_lem_2031 _ (hU i)) hn').2 aux_sym_4613
    rw [← aux_sym_223.aux_lem_19528 _ _ aux_sym_10309, neg_add_cancel, aux_sym_223.aux_eq_lem_845 aux_sym_10309] at aux_sym_4232
    exact (aux_eq_lem_12808 _ _ (hU i)).ge.trans aux_sym_4232
  have h_step_26873 : aux_decl_369 s.v (fun i => D.R.T.aux_sym_9569 (-s.β i) (D.R.U (s.x i))) ∈ D.R.T.L ρ :=
    D.R.T.toAuxStruct262.aux_lem_4523 (of_matrix_lem_78 hs.2) fun i => aux_sym_223.aux_mem_lem_1060 _ (D.R.aux_mem_lem_628 (hs.1 i))
  have hvol : D.R.T.toAuxStruct262.aux_sym_10069 n = Z.J s := by
    rw [aux_sym_10069, aux_eq_lem_6827 hs, aux_sym_1282]
    exact integral_congr_ae (Filter.Eventually.of_forall rk)
  have fin : D.R.T.rel n (aux_decl_369 s.v fun i => D.R.T.aux_sym_9569 (-s.β i) (D.R.U (s.x i))) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(D.R.T.fin n hn).1, (D.R.T.fin _ h_step_26873).2⟩)
      (D.R.T.aux_le_lem_7259 _ _ _)
  have e := aux_sym_223.aux_eq_lem_10697 hn h_step_26873
  rw [aux_sym_223.aux_sym_204, D.R.T.aux_sym_7315 le, ENNReal.toReal_zero, sub_zero, hvol, D.R.value s hs] at e
  rw [← e, ENNReal.ofReal_toReal fin]
end AuxNs2512
end aux_sym_4249
