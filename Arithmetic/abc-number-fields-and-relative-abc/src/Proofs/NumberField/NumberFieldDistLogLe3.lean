import Proofs.General.AuxLemmas1399
import Proofs.General.CardLe14
import Proofs.General.AuxLemmas511

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_6278)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

namespace AuxNs1157

variable {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem aux_le_lem_7445 {K : aux_sym_190 A n} (hK : K.AuxNs2514) : K.aux_sym_10236 + K.S.aux_sym_8911 ≤ K.L := by
  have h1 := hK.aux_sym_9445.2.2.1
  have h2 := hK.aux_le_lem_17 hK.aux_lt_lem_956.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.aux_lt_lem_956.le (hK.aux_lt_lem_883 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem aux_le_lem_6979 {K : aux_sym_190 A n} (hK : K.AuxNs2514) : 2 * K.aux_sym_10236 ≤ K.L := by
  have h1 := hK.aux_sym_9445.2.2.1
  have h2 := hK.aux_le_lem_17 hK.aux_lt_lem_956.le (show 13 < 60 by norm_num)
  have h3 := hK.aux_sym_9445.2.1
  have h4 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.aux_lt_lem_956.le (hK.aux_lt_lem_883 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem aux_le_lem_6341 {K : aux_sym_190 A n} (hK : K.AuxNs2514) : K.L ≤ K.J :=
  div_le_self hK.aux_lt_lem_956.le (hK.aux_le_lem_73 13)

theorem aux_lem_20193 {K : aux_sym_190 A n} (hK : K.AuxNs2514) (aux_sym_2765 : NnrealStruct3 K) {c : ℕ} (y : A.M.F)
    (hy : K.AuxNs1457 (K.Q ^ 43) y) (hc : c ≤ 100) : K.S.AuxNs1402 (((K.Q ^ c : ℕ) : ℝ≥0) • y) := by
  refine aux_sym_2765.low _ _ (aux_sym_2765.smul (K.Q ^ c) _ y hy) ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by have := hK.fld_374; omega) (by omega)

theorem log_nnreal_le_lem_33 (aux_sym_9680 : AuxNs3586) {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
    (hK : K.AuxNs2514) (aux_sym_2765 : FinsetCardStruct K.S) (aux_sym_1168 : AuxNs2081 K dep τ) (R : AuxNs62 K dep τ) (x : aux_sym_404 K dep) :
    K.S.AuxNs6603 K.μ fun P => (x.2 : ℕ) + 1 ≤ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 x.1) → ∀ m : ℕ,
      m * Real.log (P.1 : ℕ) + aux_decl_53 K dep (aux_decl_713 K dep x.1 x.2) + K.aux_sym_10236 ≤
        aux_decl_53 K dep (aux_decl_713 K dep x.1 ((x.2 : ℕ) + 1)) → m * Real.log (P.1 : ℕ) ≤ K.J →
      aux_sym_8306 (X := A.X P.1) R.Z ((A.aux_sym_68 P.1).aux_sym_344 ((m : ℝ≥0) • R.yp))
        (aux_sym_805 (auxDef_2226 (aux_decl_713 K dep x.1 ((x.2 : ℕ) + 1)) (aux_decl_713 K dep x.1 x.2)
          (((P.1 : ℕ) : ℤ) ^ m)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.aux_sym_5656 59) := by
  by_cases hx : (x.2 : ℕ) + 1 ≤ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 x.1)
  · have hi1 : (x.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := hx.trans (aux_sym_1168.aux_sym_9259 (G.aux_sym_788.aux_sym_73 x.1)).2.1
    have aux_sym_8999 : (x.2 : ℕ) ≤ K.Q ^ 13 + 1 := (Nat.le_succ _).trans hi1
    have aux_sym_8036 : aux_decl_713 K dep x.1 ((x.2 : ℕ) + 1) ≠ aux_decl_713 K dep x.1 x.2 := by
      intro h
      have := (aux_sym_1168.aux_sym_10164 _ _ _ _ hi1 aux_sym_8999 h).2
      omega
    have h_step_45076 : AuxNs75.int (aux_decl_713 K dep x.1 ((x.2 : ℕ) + 1)) = AuxNs75.int (aux_decl_713 K dep x.1 x.2) :=
      (aux_sym_1168.kind.1 _ _).trans (aux_sym_1168.kind.1 _ _).symm
    have aux_sym_3898 : aux_decl_53 K dep (aux_decl_713 K dep x.1 x.2) + 2 * K.aux_sym_10236 ≤
        aux_decl_53 K dep (aux_decl_713 K dep x.1 ((x.2 : ℕ) + 1)) := by
      rw [aux_sym_1168.fld_2521 _ _ aux_sym_8999, aux_sym_1168.fld_2521 _ _ hi1]
      have := aux_le_lem_6979 hK
      push_cast
      linarith
    have e1 : (fun j => aux_sym_7430 K dep τ (aux_decl_713 K dep x.1 ((x.2 : ℕ) + 1), j)) =
        aux_sym_6278 (G.aux_sym_788.aux_decl_404 x.1) ((x.2 : ℕ) + 1) :=
      funext fun j => aux_sym_1168.fld_2136 _ _ j hx
    have e0 : (fun j => aux_sym_7430 K dep τ (aux_decl_713 K dep x.1 x.2, j)) = aux_sym_6278 (G.aux_sym_788.aux_decl_404 x.1) x.2 :=
      funext fun j => aux_sym_1168.fld_2136 _ _ j (Nat.le_of_succ_le hx)
    have hint : aux_sym_437 (fun j => aux_sym_7430 K dep τ (aux_decl_713 K dep x.1 ((x.2 : ℕ) + 1), j))
        (fun j => aux_sym_7430 K dep τ (aux_decl_713 K dep x.1 x.2, j)) := by
      rw [e1, e0]
      exact aux_sym_1168.aux_sym_10025 x.1 x.2
    exact aux_sym_2765.mono (aux_sym_9680 K hK R.Z (aux_decl_53 K dep) _ _ (aux_sym_7430 K dep τ) R.yp R.aux_sym_662
      (fun δ => (aux_sym_1168.size δ).2) aux_sym_1168.card.1 aux_sym_8036 h_step_45076 aux_sym_3898 R.aux_sym_4476.1 R.aux_sym_4476.2 hint) le_rfl
      fun P _ h _ => h
  · exact aux_sym_2765.mono (aux_sym_2765.of_forall (q := fun _ => True) fun _ _ => trivial) hK.aux_le_lem_9047
      fun _ _ _ h => absurd h hx

end AuxNs1157

open AuxNs1157 in
theorem aux_lem_10275 : auxDef_3819 := by
  intro aux_sym_4862 transfer aux_sym_9492 aux_sym_2777 aux_sym_9680 A n ι _ _ K dep τ hN hS R aux_sym_9663 M h_step_54306 hM hMb
  have aux_sym_2765 := aux_sym_4862 K.S
  have aux_sym_1168 := aux_sym_9492 K dep τ hN hS
  have mk := aux_sym_2777 K hN
  have hμ := hN.aux_le_lem_9047
  have h_step_17229 := hN.aux_sym_5341.1
  have h_step_32383 := hN.aux_le_lem_2325
  have h_step_49494 := aux_sym_2765.all (Finset.univ : Finset (aux_sym_404 K dep)) K.μ _
    fun x _ => log_nnreal_le_lem_33 aux_sym_9680 hN aux_sym_2765 aux_sym_1168 R x
  have h_step_41508 := aux_sym_2765.all (Finset.range K.j₀) (K.S.aux_sym_5341 + K.S.aux_sym_5341)
    (fun l P => A.B.aux_sym_139 P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
      A.B.aux_sym_139 P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η)
    fun l hl => by
      have hU := (R.aux_sym_5050.2.2 l (Finset.mem_range.1 hl).le).1
      have h_step_36991 := (mk.mv (R.h l) (R.U l) hU.1).2.2.1 _ hU
      have hQ : 0 < K.Q := by have := hN.fld_374; omega
      have hU' := mk.low _ _ hU (Nat.pow_le_pow_right hQ (by norm_num))
      have h_step_19032 := mk.low _ _ h_step_36991 (Nat.pow_le_pow_right hQ (by norm_num))
      exact aux_sym_2765.and
        (aux_sym_2765.mono (transfer K.S _ _ (aux_lem_20193 hN mk _ hU le_rfl) h_step_19032).2.2 le_rfl
          fun _ _ h => h.1)
        (aux_sym_2765.mono (transfer K.S _ _ (aux_lem_20193 hN mk _ h_step_36991 le_rfl) hU').2.2 le_rfl
          fun _ _ h => h.1)
  have hy₀ : K.S.AuxNs1402 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) := by
    have h0 := (R.aux_sym_5050.2.2 0 (Nat.zero_le _)).1
    rw [R.aux_sym_5050.1] at h0
    exact aux_lem_20193 hN mk _ h0 (by norm_num)
  have h_step_5210 := aux_sym_2765.all aux_sym_9663.toFinset K.S.aux_sym_5341
    (fun ω P => A.B.aux_sym_139 P.1 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η)
    fun ω _ => aux_sym_2765.mono (transfer K.S _ _ hy₀
      (mk.low 1 _ (R.fld_2411 ω).1 (hN.aux_le_lem_971 200))).2.2 le_rfl fun _ _ h => h.1
  have h_step_47231 := aux_sym_2765.depth M (K.Q * K.J) hM hMb
  have aux_sym_6767 := aux_sym_2765.and (aux_sym_2765.and (aux_sym_2765.and h_step_49494 h_step_41508) h_step_5210) h_step_47231
  have h_step_4224 := hN.aux_lt_lem_883 15
  have hU : ((Finset.univ : Finset (aux_sym_404 K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast aux_sym_1168.card.2.1
  have h_step_8187 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.aux_le_lem_42 (show 1 ≤ 15 by norm_num)
  have h_step_21208 : 2 * (K.Q : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by linarith [hN.aux_lt_lem_883 2]) (hN.aux_le_lem_2126 (show 2 < 15 by norm_num))
  have hC : (aux_sym_9663.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le aux_sym_9663).trans h_step_54306) h_step_8187
  have hR : ((Finset.range K.j₀).card : ℝ) ≤ (K.Q : ℝ) ^ 2 := by
    rw [Finset.card_range]; exact_mod_cast hN.depth.2.2
  have h_step_38694 : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right (by simpa using hN.aux_le_lem_42 (show 1 ≤ 20 by norm_num))
      hN.aux_lt_lem_956.le).trans hN.aux_le_lem_5942
  have t1 := mul_le_mul_of_nonneg_right hU hμ
  have t2 := mul_le_mul hC h_step_32383 h_step_17229 h_step_4224.le
  have aux_sym_9222 : ((Finset.range K.j₀).card : ℝ) * (K.S.aux_sym_5341 + K.S.aux_sym_5341) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc ((Finset.range K.j₀).card : ℝ) * (K.S.aux_sym_5341 + K.S.aux_sym_5341)
        ≤ (K.Q : ℝ) ^ 2 * (K.μ + K.μ) :=
          mul_le_mul hR (by linarith) (by linarith) (hN.aux_lt_lem_883 2).le
      _ = 2 * (K.Q : ℝ) ^ 2 * K.μ := by ring
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_le_mul_of_nonneg_right h_step_21208 hμ
  have aux_sym_8421 : 2 * ((K.Q : ℝ) * K.J) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc 2 * ((K.Q : ℝ) * K.J) ≤ 2 * K.μ := by linarith
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
        mul_le_mul_of_nonneg_right (le_trans (by linarith [hN.aux_le_lem_3416]) h_step_8187) hμ
  have h_step_40367 := mul_le_mul_of_nonneg_right (hN.aux_le_lem_2126 (show 15 < 60 by norm_num)) hμ
  obtain ⟨P, hP, ⟨⟨hPs, h_step_1237⟩, hPc⟩, h_step_28935⟩ := aux_sym_2765.aux_sym_7923 aux_sym_6767 (hN.card_lt_lem_9 (by nlinarith))
  have hlq : Real.log (P.1 : ℕ) ≤ K.S.aux_sym_8911 := (K.S.hP P hP).2
  have h_step_49658 : 0 < Real.log (P.1 : ℕ) := Real.log_pos (by exact_mod_cast P.1.2.one_lt)
  have h_step_45742 := aux_le_lem_7445 hN
  have h_step_3617 := aux_le_lem_6341 hN
  have hzJ := hN.aux_sym_9445.2.2.1
  have hzs := hN.aux_sym_9445.1
  have hpos : 0 ≤ (K.L - K.aux_sym_10236) / Real.log (P.1 : ℕ) := div_nonneg (by linarith) h_step_49658.le
  have hhi : (⌊(K.L - K.aux_sym_10236) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) ≤ K.L - K.aux_sym_10236 :=
    (le_div_iff₀ h_step_49658).1 (Nat.floor_le hpos)
  have hlo : K.L - K.aux_sym_10236 <
      ((⌊(K.L - K.aux_sym_10236) / Real.log (P.1 : ℕ)⌋₊ : ℝ) + 1) * Real.log (P.1 : ℕ) :=
    (div_lt_iff₀ h_step_49658).1 (Nat.lt_floor_add_one _)
  have h_step_8699 : 0 < ⌊(K.L - K.aux_sym_10236) / Real.log (P.1 : ℕ)⌋₊ :=
    Nat.floor_pos.2 ((one_le_div h_step_49658).2 (by linarith))
  refine ⟨P.1, ⌊(K.L - K.aux_sym_10236) / Real.log (P.1 : ℕ)⌋₊,
    ⟨(hN.aux_sym_3054 P hP).2, h_step_8699, by linarith, hhi, fun β i hi => ?_,
      fun l hl => h_step_1237 l (Finset.mem_range.2 hl)⟩, h_step_28935,
    fun ω hω => hPc ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (aux_sym_1168.aux_sym_9259 (G.aux_sym_788.aux_sym_73 β)).2.1)
  have aux_sym_3898 : (⌊(K.L - K.aux_sym_10236) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) +
      aux_decl_53 K dep (aux_decl_713 K dep β i) + K.aux_sym_10236 ≤ aux_decl_53 K dep (aux_decl_713 K dep β (i + 1)) := by
    rw [aux_sym_1168.fld_2521 β i hi1.le, aux_sym_1168.fld_2521 β (i + 1) hi1]
    push_cast
    linarith
  exact hPs ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ aux_sym_3898 (by linarith)

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020
open aux_sym_5167.E (auxDef_263)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

namespace AuxNs719

variable {A : AuxStruct6} {n : ℕ} {ι : Type}

theorem aux_eq_lem_14892 {σ τ ρ C : Type} (φ : (σ → ℤ) → τ → ℤ)
    (ψ : (τ → ℤ) → ρ → ℤ) :
    aux_sym_805 (C := C) (ψ ∘ φ) = aux_sym_805 ψ ∘ aux_sym_805 φ := rfl

theorem aux_eq_lem_14281 {σ C : Type} : aux_sym_805 (C := C) (id : (σ → ℤ) → σ → ℤ) = id := rfl

section
variable (K : aux_sym_190 A n) (dep : ι → ℕ)

def auxDef_13106 (u : ℤ) (c : aux_sym_788 dep → ℕ) (v : aux_sym_6119 K dep → ℤ) : aux_sym_6119 K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (aux_decl_713 K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

variable {K dep}

theorem aux_eq_lem_2355 (u : ℤ) : auxDef_13106 K dep u 0 = id := by
  funext v x
  cases x with
  | inl x => simp [auxDef_13106]
  | inr x => rfl

theorem eq_of_nnreal_lem_546 (τ : ι → ℝ≥0) (u : ℤ) :
    auxDef_13106 K dep u (fun β => aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β)) = aux_sym_3809 K dep τ u := by
  funext v x
  cases x <;> rfl

theorem aux_eq_lem_15801 (β : aux_sym_788 dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    aux_decl_713 K dep β (i + 1) = .inl (β, ⟨i, h⟩) := by
  change Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt h])

theorem finset_sum_lem_3 (u : ℤ) (c : aux_sym_788 dep → ℕ) (v : aux_sym_6119 K dep → ℤ)
    (β : aux_sym_788 dep) {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    auxDef_13106 K dep u c v (aux_decl_713 K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (aux_decl_713 K dep β k) := by
  cases i with
  | zero => simp [auxDef_13106, aux_decl_713]
  | succ j =>
    rw [aux_eq_lem_15801 β (by omega)]
    simp only [auxDef_13106]
    simp only [hi, ↓reduceIte]

theorem aux_lem_32338 [DecidableEq ι] (u : ℤ) (c : aux_sym_788 dep → ℕ) (β : aux_sym_788 dep)
    (hc : c β < K.Q ^ 13 + 1) :
    auxDef_13106 K dep u (c + Pi.single β 1) =
      auxDef_2226 (aux_decl_713 K dep β (c β + 1)) (aux_decl_713 K dep β (c β)) u ∘ auxDef_13106 K dep u c := by
  funext v x
  have hr := aux_eq_lem_15801 (K := K) β hc
  simp only [Function.comp_apply, auxDef_2226]
  by_cases hx : x = aux_decl_713 K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, finset_sum_lem_3 u c v β le_rfl hc.le, hr]
    simp only [auxDef_13106, Pi.add_apply, Pi.single_eq_same, le_refl, ↓reduceIte,
      show ¬ (c β + 1 ≤ c β) from by omega]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ c β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show c β + 1 - k = (c β - k) + 1 by omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    cases x with
    | inr x => rfl
    | inl x =>
      obtain ⟨β', i'⟩ := x
      have h_step_28198 : ((i' : ℕ) + 1 ≤ (c + Pi.single β 1 : aux_sym_788 dep → ℕ) β') ↔
          ((i' : ℕ) + 1 ≤ c β') := by
        by_cases hb : β' = β
        · subst hb
          have aux_sym_8036 : (i' : ℕ) ≠ c β' := by
            intro he
            apply hx
            rw [hr]
            congr
            exact Fin.ext he
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp [hb]
      simp only [auxDef_13106]
      by_cases h1 : (i' : ℕ) + 1 ≤ c β'
      · simp only [h1, h_step_28198.mpr h1, ↓reduceIte]
      · have h2 := mt h_step_28198.mp h1
        simp only [h1, h2, ↓reduceIte]

end

theorem sum_le_of_nnreal_lem_3 [Fintype ι] [DecidableEq ι] (h_step_38888 : distDef_3) {K : aux_sym_190 A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (aux_sym_8186 : AuxNs2081 K dep τ) {q : Nat.Primes}
    (Z : aux_sym_6119 K dep × K.C → auxDef_263) (pt : A.X q) (u : ℤ)
    {p δ : ℝ} (aux_sym_5944 : ∀ α, Loc (Z α))
    (aux_sym_5024 : ∀ (β : aux_sym_788 dep) (i : ℕ), i + 1 ≤ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) →
      aux_sym_8306 Z pt (aux_sym_805 (auxDef_2226 (aux_decl_713 K dep β (i + 1)) (aux_decl_713 K dep β i) u)) p δ) :
    ∀ (N : ℕ) (c : aux_sym_788 dep → ℕ), (∀ β, c β ≤ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β)) → ∑ β, c β = N →
      aux_sym_8306 Z pt (aux_sym_805 (auxDef_13106 K dep u c)) (N * p) (N * δ) := by
  obtain ⟨aux_sym_8526, -, hcomp, -⟩ := h_step_38888 Z pt aux_sym_5944
  intro N
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [aux_eq_lem_2355, aux_eq_lem_14281] using aux_sym_8526
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra aux_sym_3246
      push Not at aux_sym_3246
      simp [aux_sym_3246] at hsum
    set c₀ := Function.update c β (c β - 1) with hc₀
    have hsplit : c = c₀ + Pi.single β 1 := by
      funext β'
      by_cases hb : β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have h_step_24555 : ∑ β', c₀ β' = N := by
      have := hsum
      rw [hsplit] at this
      simpa [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] using this
    have h_step_407 : ∀ β', c₀ β' ≤ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simp only [c₀, Function.update_self]; exact (Nat.sub_le _ _).trans (hle _)
      · simp only [c₀, Function.update_of_ne hb]; exact hle β'
    have h_step_41560 : c₀ β + 1 = c β := by simp [c₀]; omega
    have htop : c₀ β + 1 ≤ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) := h_step_41560 ▸ hle β
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (aux_sym_8186.aux_sym_9259 (G.aux_sym_788.aux_sym_73 β)).2.1
      omega
    have h_step_27897 := hcomp _ _ _ _ _ _ (ih c₀ h_step_407 h_step_24555) (aux_sym_5024 β (c₀ β) htop)
    rw [← aux_eq_lem_14892, ← aux_lem_32338 u c₀ β hQ, ← hsplit] at h_step_27897
    convert h_step_27897 using 1 <;> push_cast <;> ring

end AuxNs719

open AuxNs719 in
theorem aux_lem_11909 : auxDef_13818 := by
  intro h_step_14993 h_step_38888 A n ι _ _ K dep τ h_step_39464 h_step_19888 q Z pt u p δ aux_sym_5944 hp hδ aux_sym_5024
  have aux_sym_8186 := h_step_14993 K dep τ h_step_39464 h_step_19888
  obtain ⟨-, hmono, -, -⟩ := h_step_38888 Z pt aux_sym_5944
  have hN : ∑ β : aux_sym_788 dep, aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) ≤ K.Q ^ 15 :=
    calc ∑ β : aux_sym_788 dep, aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) ≤ ∑ _β : aux_sym_788 dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (aux_sym_8186.aux_sym_9259 _).2.1
      _ = Fintype.card (aux_sym_404 K dep) := by simp [aux_sym_404, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := aux_sym_8186.card.2.1
  have hN' : ((∑ β : aux_sym_788 dep, aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have h_step_27897 := sum_le_of_nnreal_lem_3 h_step_38888 aux_sym_8186 Z pt u aux_sym_5944 (fun β i hi => aux_sym_5024 β i hi) _
    (fun β => aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β)) (fun _ => le_rfl) rfl
  rw [eq_of_nnreal_lem_546] at h_step_27897
  exact hmono _ _ _ _ _ h_step_27897 (mul_le_mul_of_nonneg_right hN' hp)
    (mul_le_mul_of_nonneg_right hN' hδ)

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

namespace AuxNs6711

variable {A : AuxStruct6} {q : Nat.Primes}

theorem dist_nnreal_le_lem_17 (m : ℕ) (y y' : A.M.F) :
    dist ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y)) ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.aux_sym_68 q).dist_nnreal_eq_zero_lem _ _).1.trans ?_
  rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (aux_sym_6440.dist_le_lem_184 (A.aux_sym_68 q).aux_sym_1852 y y') (Nat.cast_nonneg m)

theorem dist_nnreal_le_lem_21 (g : aux_sym_4202) (m : ℕ) (y : A.M.F) :
    dist (g • (A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y)) ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y)) ≤ m * dist (g • y) y := by
  have h : g • (A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y) = (A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • (g • y)) :=
    (A.aux_eq_lem_8588 q g ((m : ℝ≥0) • y) y ((A.aux_sym_68 q).aux_sym_344 y)).1.symm.trans
      (congrArg (A.aux_sym_68 q).aux_sym_344 (A.toAuxStruct53.eq_of_nnreal_lem_290 g (m : ℝ≥0) y))
  rw [h]
  exact dist_nnreal_le_lem_17 m (g • y) y

end AuxNs6711

open AuxNs6711 in
theorem aux_lem_30393 : auxDef_10519 := by
  intro aux_sym_9492 aux_sym_5956 aux_sym_9045 aux_sym_7655 aux_sym_4745 aux_sym_4086 aux_sym_6576 A n ι _ _ K dep τ hK hS R q m hG
  have h_step_45265 := aux_sym_9492 K dep τ hK hS
  have h_step_28269 := aux_sym_5956 K dep τ hK hS
  have hloc : ∀ α, Loc (R.Z α) := R.aux_sym_662.1
  have h_step_34892 : ∀ α, K.aux_sym_10236 ≤ aux_decl_53 K dep α := fun α => (h_step_45265.size α).2
  have aux_sym_9871 : K.S.AuxStruct302 R.Z ((10 : ℕ) * K.π) :=
    ((aux_sym_7655 K hK).2 R.Z (aux_decl_53 K dep) R.aux_sym_662 h_step_45265.card.1).1 h_step_34892 10 (by norm_num)
  have hc : (1 : ℕ) + 1 ≤ K.Q ^ 59 := by
    have h := hK.aux_le_lem_7539 (i := 0) (j := 59) (by norm_num)
    rw [pow_zero, mul_one] at h
    linarith
  have h_step_12285 : 1 ≤ K.aux_sym_5656 60 := hK.aux_le_lem_8983 le_rfl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨?_, ?_, ?_⟩
  ·
    have hL := aux_sym_6576 K dep τ hK hS q R.Z ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • R.yp)) (((q : ℕ) : ℤ) ^ m)
      (K.π / (K.Q : ℝ) ^ 20) (m * K.aux_sym_5656 59) hloc (div_nonneg hK.aux_sym_10912.1.le (hK.aux_lt_lem_883 20).le)
      (mul_nonneg hm (hK.aux_lt_lem_457 59).le) hG.step
    have hB := (aux_sym_4086 R.Z ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • R.yp)) hloc).2.2.2 _ _ _ (R.aux_sym_283 q m) hL
    have h5 := aux_sym_4745 K hK R.Z (K.aux_sym_6674 _) (aux_decl_275 K dep τ) (aux_sym_7430 K dep τ) R.y₀ R.yp (K.aux_sym_5656 60) (K.aux_sym_5656 60)
      100 100 1 1 aux_sym_9871 R.fld_1797 R.aux_sym_4476.2 (by norm_num) (by norm_num) hc
    have hdist : dist R.yp R.y₀ ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.aux_sym_5656 60 + K.aux_sym_5656 60 + 1) := by
      rw [dist_comm]
      linarith [(abs_le.1 h5.1).2, h_step_28269.aux_sym_1207]
    have hd : dist ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • R.yp)) (R.aux_sym_283 q m) ≤
        m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.aux_sym_5656 60 + K.aux_sym_5656 60 + 1)) :=
      (dist_nnreal_le_lem_17 m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left hdist hm)
    have e1 : (K.Q : ℝ) ^ 15 * (m * K.aux_sym_5656 59) = m * K.aux_sym_5656 44 := by
      rw [mul_left_comm, hK.aux_eq_lem_9808 (a := 15) (i := 44) (j := 59) (by norm_num)]
    have h_step_21208 : 100 ≤ (K.Q : ℝ) ^ 2 := by
      have h := hK.aux_le_lem_2126 (i := 0) (j := 2) (by norm_num)
      rwa [pow_zero, mul_one] at h
    have hunit : K.aux_sym_5656 44 + 2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.aux_sym_5656 60 + K.aux_sym_5656 60 + 1)) ≤
        2 * (K.Q : ℝ) ^ 2 * K.lam := by
      have h_step_20334 : K.aux_sym_5656 44 ≤ K.lam :=
        (hK.aux_le_lem_9100 (i := 0) (j := 44) (by norm_num)).trans_eq aux_sym_190.AuxNs2514.aux_eq_lem_16061
      have h_step_14821 : K.aux_sym_5656 60 ≤ K.lam :=
        (hK.aux_le_lem_9100 (i := 0) (j := 60) (by norm_num)).trans_eq aux_sym_190.AuxNs2514.aux_eq_lem_16061
      have hQl : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := mul_le_mul_of_nonneg_right h_step_21208 hK.aux_sym_9855.le
      linarith [hK.aux_le_lem_6335]
    have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
      rw [hK.aux_lem_21413 K.π (a := 15) (i := 5) (j := 20) (by norm_num)]
      have h := hK.aux_le_lem_2126 (i := 0) (j := 5) (by norm_num)
      rw [pow_zero, mul_one] at h
      exact div_le_div_of_nonneg_left hK.aux_sym_10912.1.le (by norm_num) (by linarith)
    refine (aux_sym_4086 R.Z (R.aux_sym_283 q m) hloc).2.1 _ _ _ _ _ hB hp ?_
    rw [e1]
    have h_step_53620 := mul_le_mul_of_nonneg_left hunit hm
    nlinarith [hd, h_step_53620]
  ·
    intro g hoff
    have h_step_52002 : AuxNs6477 (R.Z ∘ Prod.map Sum.inl id) (K.aux_decl_311 (aux_decl_53 K dep ∘ Sum.inl)) 0 :=
      aux_sym_5167.E.aux_lem_24737.1 R.Z _ 0 R.aux_sym_662
        ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
    have h_step_19310 : K.S.AuxStruct302 (R.Z ∘ Prod.map Sum.inl id) ((10 : ℕ) * K.π) :=
      ((aux_sym_7655 K hK).2 _ (aux_decl_53 K dep ∘ Sum.inl) h_step_52002 h_step_45265.card.2.1).1 (fun α => h_step_34892 _) 10
        (by norm_num)
    have aux_sym_3375 : aux_sym_7624 id (K.aux_sym_6674 (aux_sym_404 K dep)) (K.aux_sym_6674 (aux_sym_404 K dep)) :=
      ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    have h_step_18213 : aux_sym_10349 (auxDef_1178 g (R.Z ∘ Prod.map Sum.inl id)) (aux_sym_387 id (R.Z ∘ Prod.map Sum.inl id))
        ((1 : ℕ) * K.π) := by
      rw [Nat.cast_one, one_mul]
      exact hoff
    have h2 := (aux_sym_9045 K hK (R.Z ∘ Prod.map Sum.inl id) (K.aux_sym_6674 (aux_sym_404 K dep))).carry
      (R.Z ∘ Prod.map Sum.inl id) id (K.aux_sym_6674 (aux_sym_404 K dep)) g (aux_sym_10625 K dep τ) R.y₀ (K.aux_sym_5656 60) 99 1 1
      (fun α => hloc _) h_step_18213 aux_sym_3375 R.aux_sym_4390
    have h3 := aux_sym_4745 K hK (R.Z ∘ Prod.map Sum.inl id) (K.aux_sym_6674 (aux_sym_404 K dep)) (aux_sym_10625 K dep τ) (aux_sym_10625 K dep τ)
      (g • R.y₀) R.y₀ (K.aux_sym_5656 60) (K.aux_sym_5656 60) 99 100 1 1 h_step_19310 h2 R.aux_sym_4390 (by norm_num) (by norm_num) hc
    have hy : dist (g • R.y₀) R.y₀ ≤ 3 * K.aux_sym_5656 60 := by
      linarith [(abs_le.1 h3.1).2, h3.2.2.2.2]
    exact (dist_nnreal_le_lem_21 g m R.y₀).trans (mul_le_mul_of_nonneg_left hy hm)
  ·
    have h4 := aux_sym_4745 K hK R.Z (K.aux_sym_6674 _) (aux_decl_275 K dep τ) (aux_decl_275 K dep τ) R.y₀ R.y₀ (K.aux_sym_5656 60) (K.aux_sym_5656 60)
      100 100 1 1 aux_sym_9871 R.fld_1797 R.fld_1797 (by norm_num) (by norm_num) hc
    have hN : 0 ≤ aux_sym_2804 R.y₀.aux_sym_2728 := by
      have h := dist_nonneg (x := (A.aux_sym_68 q).aux_sym_344 R.y₀) (y := AuxNs423.o)
      rwa [aux_sym_9762.dist_eq_lem_21] at h
    have hlu : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hK.aux_sym_9445.1]
    unfold distLogDef AuxNs62.aux_sym_283
    rw [aux_sym_9762.dist_eq_lem_21, aux_sym_6440.eq_of_nnreal_lem_268, aux_eq_lem_14871, NNReal.coe_natCast]
    calc Real.log (q : ℕ) * (m * aux_sym_2804 R.y₀.aux_sym_2728) = (m * Real.log (q : ℕ)) * aux_sym_2804 R.y₀.aux_sym_2728 := by ring
      _ ≤ K.L * aux_sym_2804 R.y₀.aux_sym_2728 := mul_le_mul_of_nonneg_right hlu hN
      _ ≤ K.L * (aux_sym_1573 K.S (aux_decl_275 K dep τ) 0 + K.aux_sym_5656 60) :=
          mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h4.2.2.1).2]) hK.aux_sym_9473.le
      _ = K.L * aux_sym_1573 K.S (aux_decl_275 K dep τ) 0 + K.aux_sym_5656 73 * K.J := by rw [mul_add, aux_sym_190.AuxNs2514.aux_eq_lem_15160]
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by
          have h_step_8553 : K.aux_sym_5656 73 ≤ K.lam :=
            (hK.aux_le_lem_9100 (i := 0) (j := 73) (by norm_num)).trans_eq aux_sym_190.AuxNs2514.aux_eq_lem_16061
          have h_step_21241 := hK.aux_le_lem_2126 (i := 0) (j := 8) (by norm_num)
          rw [pow_zero, mul_one] at h_step_21241
          have h_step_17263 : K.aux_sym_5656 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lam / 2 * K.J :=
            mul_le_mul_of_nonneg_right (by nlinarith [hK.aux_sym_9855]) hK.aux_lt_lem_956.le
          linarith [h_step_28269.all]

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end
