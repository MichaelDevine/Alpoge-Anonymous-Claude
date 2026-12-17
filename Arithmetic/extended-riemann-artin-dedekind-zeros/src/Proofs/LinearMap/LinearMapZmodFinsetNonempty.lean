module
public import Proofs.General.AuxLemmas1422

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open AuxNs429

lemma aux_lem_23239 (m l : ℕ) : Nonempty (zmodDef m × zmodDef l ≃+ zmodDef (m + l)) :=
  ⟨(LinearEquiv.ofFinrankEq (R := ZMod 2) _ _ (by simp)).toAddEquiv⟩

variable {k : aux_sym_584} {aux_sym_9236 : AuxStruct72} {P : aux_sym_25}

private lemma aux_eq_zero_lem_195 (j : ℕ) : (P.aux_sym_2504 k).H j =
    if j = 0 then P.h else if j < P.i₁ k then P.fld_2249 else if j < P.aux_sym_10537 k then P.fld_1787 else P.h := rfl
private lemma aux_le_lem_6372 : 1 ≤ P.i₁ k := by unfold aux_sym_25.i₁; omega
private lemma aux_le_lem_9345 : P.i₁ k ≤ P.aux_sym_10537 k := by unfold aux_sym_25.aux_sym_10537; omega

lemma aux_lem_7502 (h : aux_sym_5591 k aux_sym_9236 P) : (P.aux_sym_2504 k).Flat 1 (1 + k.e * P.I₁) P.fld_2249 :=
  ⟨le_rfl, by rw [aux_eq_zero_lem_195, ite_eq_left rfl]; exact h.hH, fun j hj hj' => by
    rw [aux_eq_zero_lem_195, ite_eq_right (by omega), ite_eq_left (show j < P.i₁ k from hj')]⟩
lemma aux_lem_7407 (h : aux_sym_5591 k aux_sym_9236 P) : (P.aux_sym_2504 k).Flat (P.i₁ k) (P.aux_sym_10537 k) P.fld_1787 := by
  have := aux_le_lem_6372 (k := k) (P := P)
  refine ⟨this, ?_, fun j hj hj' => ?_⟩
  · rcases Nat.eq_zero_or_pos (P.i₁ k - 1) with h0 | h0
    · rw [aux_eq_zero_lem_195, ite_eq_left h0]; exact h.hH.trans h.HH
    · rw [aux_eq_zero_lem_195, ite_eq_right (by omega), ite_eq_left (by omega)]; exact h.HH
  · rw [aux_eq_zero_lem_195, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj']
lemma aux_lem_32110 (r) : (P.aux_sym_2504 k).Flat (P.aux_sym_10537 k + 1) r P.h := by
  have := aux_le_lem_6372 (k := k) (P := P); have := aux_le_lem_9345 (k := k) (P := P)
  refine ⟨by omega, le_of_eq ?_, fun j hj hj' => ?_⟩ <;>
    rw [aux_eq_zero_lem_195, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma AuxNs6451.aux_lem_24997 (p : AuxNs6451) : p.Le p := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
private lemma AuxNs6451.aux_lem_6900 (p : AuxNs6451) : AuxNs6451.Le (⟨0, 0, 0, 0, 0⟩ + p) p :=
  ⟨(zero_add _).le, (zero_add _).le, (zero_add _).le, (zero_add _).le, (zero_add _).le⟩
private lemma AuxNs6451.aux_eq_lem_1054 (p : AuxNs6451) : (⟨0, 0, 0, 0, 0⟩ + p : AuxNs6451).aux_sym_2 = p.aux_sym_2 := zero_add _

lemma aux_sym_1260 (h : aux_sym_5591 k aux_sym_9236 P) (X : logDef_52 aux_sym_9236.x aux_sym_9236.C aux_sym_9236.C₂) (Y : AuxNs397 aux_sym_9236.e' aux_sym_9236.x aux_sym_9236.C aux_sym_9236.C₃) (hK : 0 < aux_sym_9236.K) {φ}
    (hφ : auxDef_6598 (aux_sym_9236.x + 1) aux_sym_9236.K P.C₀ P.C₀' aux_sym_9236.β P.n φ) {J₁ J₂ Kv : Type} [Fintype J₁] [Fintype J₂] [Fintype Kv]
    (h1 : card J₁ ≤ card P.aux_sym_5425 * card (P.auxDef_13422 k) + (P.π + (P.aux_sym_4644 + (P.aux_sym_9152 * 2 + P.aux_sym_4055)))) (h2 : card J₂ ≤ P.W₀ + P.aux_sym_1473)
    (h3 : card Kv ≤ P.aux_sym_2424 k) (i) (hi : P.aux_sym_10537 k + 1 ≤ i) (hr : i + (P.aux_sym_3409 k aux_sym_9236).aux_sym_2 ≤ P.r k aux_sym_9236) :
    @Box _ _ (P.aux_sym_1603 k aux_sym_9236 φ) (P.aux_sym_2504 k) P.h i (P.aux_sym_3409 k aux_sym_9236) _ (both
      (auxDef_5452 (T := P.T) (J := J₁) (AuxStruct224 := Fin P.T ⊕ Fin P.T) (Kv := zmodDef (P.l + 1)))
      (both (auxDef_5452 (J := J₂) (AuxStruct224 := Fin P.T ⊕ Fin P.T) (Kv := Kv))
        (prodDef_32 (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.aux_sym_2730))) (AuxStruct224 := Fin (P.aux_sym_2730 - 2)) (Kv := Fin 2)))) := by
  let _ : Val := P.aux_sym_1603 k aux_sym_9236 φ
  have env : auxDef_835 (P.aux_sym_1603 k aux_sym_9236 φ) (P.aux_sym_2504 k) aux_sym_9236.x aux_sym_9236.C P.T P.h (P.aux_sym_10537 k + 1) (P.r k aux_sym_9236) P.v₀ aux_sym_9236.K P.n :=
    ⟨aux_lem_32110 _, h.aux_sym_647, h.aux_sym_8380, h.aux_sym_3929, h.aux_sym_3541, hK, P.C₀, P.C₀', aux_sym_9236.β, φ, hφ,
      fun j h1 h2 => (Val.aux_lem_4484 h1 h2).mono Val.aux_lem_1442, h.aux_sym_3114, h.aux_sym_8301, h.aux_sym_651, h.aux_sym_6903⟩
  have e0 : (P.aux_sym_7898 aux_sym_9236 (2 ^ (P.l + 1))).aux_sym_2 = 3 * P.AuxNs34 := rfl
  have e1 : (P.aux_sym_7898 aux_sym_9236 (P.aux_sym_2424 k)).aux_sym_2 = 3 * P.AuxNs34 := rfl
  have aux_sym_755 : (P.aux_sym_3044 aux_sym_9236).aux_sym_2 = P.lam := rfl
  have e2 : (P.aux_sym_7898 aux_sym_9236 (P.aux_sym_2424 k) + P.aux_sym_3044 aux_sym_9236).aux_sym_2 = 3 * P.AuxNs34 + P.lam := rfl
  have aux_sym_7858 : (P.aux_sym_3409 k aux_sym_9236).aux_sym_2 = 3 * P.AuxNs34 + (3 * P.AuxNs34 + P.lam) := rfl
  have hF := aux_lem_32110 (k := k) (P := P) (P.r k aux_sym_9236)
  have aux_sym_10729 := X _ _ _ _ _ _ _ _ _ env i _ (P.T + P.T) (2 ^ (P.l + 1)) P.v P.AuxNs34 hi (by omega) rfl h.aux_sym_1278 h.aux_sym_6117 h.aux_sym_6508 h.aux_sym_3861
    h.aux_sym_3822 J₁ (Fin P.T ⊕ Fin P.T) (zmodDef (P.l + 1)) h1 (by simp) (by simp)
  have aux_sym_7296 := X _ _ _ _ _ _ _ _ _ env (i + (3 * P.AuxNs34 + 0)) (P.W₀ + P.aux_sym_1473) (P.T + P.T) (P.aux_sym_2424 k) P.v P.AuxNs34 (by omega)
    (by omega) rfl h.aux_sym_6916 h.aux_sym_7251 h.aux_sym_5706 h.aux_sym_3861 h.aux_sym_3822 J₂ (Fin P.T ⊕ Fin P.T) Kv h2 (by simp) h3
  have aux_sym_1455 := Y _ _ _ _ _ _ _ _ _ env (i + (3 * P.AuxNs34 + 0) + (3 * P.AuxNs34 + 0)) P.W₃ P.aux_sym_2730 P.kt P.z P.lam P.v (by omega)
    (by omega) h.aux_sym_9650 h.aux_sym_2494 h.aux_sym_4752 h.aux_sym_7809 h.aux_sym_5396 h.aux_sym_4412 h.aux_sym_1153 h.aux_sym_3457 h.aux_sym_1140 (Fin P.W₃) (Fin (2 ^ (2 * P.aux_sym_2730)))
    (Fin (P.aux_sym_2730 - 2)) (Fin 2) (by simp) (by simp) (by have := h.aux_sym_10319; simp; omega)
  have aux_sym_7779 : ∀ {J AuxStruct224 Kv : Type} (x : zmodDef P.T → J × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F), AuxNs5954 (auxDef_5452 x) := fun _ => AuxNs5954.aux_sym_294 _
  have aux_sym_8766 : ∀ x, AuxNs5954 (prodDef_32 (T := P.T) (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.aux_sym_2730))) (AuxStruct224 := Fin (P.aux_sym_2730 - 2))
    (Kv := Fin 2) x) := fun _ => AuxNs5954.aux_decl_100 fun _ => AuxNs5954.aux_decl_100 fun _ => AuxNs5954.aux_sym_294 _
  exact Box.both aux_sym_10729 (Box.both aux_sym_7296 aux_sym_1455 aux_sym_7779 aux_sym_8766 (hF.aux_sym_60 (by omega) (by omega) (by omega))) aux_sym_7779
    (fun x => (aux_sym_7779 _).mul (aux_sym_8766 _)) (hF.aux_sym_60 hi (by omega) (by omega))

lemma aux_decl_89 (h : aux_sym_5591 k aux_sym_9236 P) (L : AuxNs345 k.a k.e k.K k.n₀) (X : logDef_52 aux_sym_9236.x aux_sym_9236.C aux_sym_9236.C₂) (Y : AuxNs397 aux_sym_9236.e' aux_sym_9236.x aux_sym_9236.C aux_sym_9236.C₃)
    (hK : 0 < aux_sym_9236.K) {φ} (hφ : auxDef_6598 (aux_sym_9236.x + 1) aux_sym_9236.K P.C₀ P.C₀' aux_sym_9236.β P.n φ) {V₁ : Val} {E : (P.auxDef_4035 k → F) → aux_sym_7418}
    (v1 : V₁.AuxNs149 P.D₁ 0 (1 + k.e * P.I₁)) (v2 : V₁.a = P.α k) (v3 : card V₁.aux_sym_2849 ≤ 2 * (k.e * P.I₁))
    (hE : @aux_sym_5976 V₁ _ (P.y₂ k) E) (ε ψ cn) (j : Fin (P.H + 1)) :
    @auxDef_4204 (P.aux_sym_1603 k aux_sym_9236 φ) (P.aux_sym_2504 k) (P.aux_sym_2235 k ε ψ cn) E P.h (1 + k.e * P.I₁ + j * P.k₁ k) (P.k₁ k) P.c
      ((P.pre k).S + (P.pre k).cm) (P.aux_sym_10537 k + 1) (P.r k aux_sym_9236) (P.p k aux_sym_9236) := by
  have hj : (j : ℕ) * P.k₁ k + P.k₁ k ≤ (P.H + 1) * P.k₁ k := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ j.isLt
  have h_step_33768 : 1 + k.e * P.I₁ + j * P.k₁ k + P.k₁ k ≤ P.aux_sym_10537 k := by simp only [aux_sym_25.aux_sym_10537, aux_sym_25.i₁]; omega
  have hk₁ : P.k₁ k = k.e * P.I₂ + 1 := rfl
  obtain ⟨ε₂⟩ := aux_lem_23239 P.T₂ P.l₂
  obtain ⟨-, E', -, -, -, h_step_4308, h_step_2949, -, hS⟩ := L V₁ P.D₁ (1 + k.e * P.I₁ + j * P.k₁ k) P.l₂ P.I₂ P.aux_sym_1212 P.fld_1923 P.aux_sym_7974
    (k.a * P.I₂ + 1) P.γ₂ P.fld_2379 (v1.mono le_rfl le_rfl (by omega)) h.aux_sym_7635 (by rw [v2]; exact h.aux_sym_4725) h.aux_sym_5959 h.aux_sym_6145 h.aux_sym_8537
    h.aux_sym_9517 h.aux_sym_8646 h.aux_sym_8364 h.aux_sym_3762 h.aux_sym_9909 le_rfl (by
      rw [card_eq_lem_166, v2]; have := h.aux_sym_2429; have := Nat.mul_le_mul_right (4 * 4 ^ P.α k) v3; omega)
  have hS' := hS P.T₂ (P.T₂ + P.l₂) (P.y₂ k) (P.n₂ k) P.σ₃ ε₂ (P.auxDef_4035 k)
    ⟨P.aux_sym_2504 k, P.fld_1787, 1 + k.e * P.I₁ + j * P.k₁ k, P.W₀ * 2 ^ P.T, P.c₂, P.σ₂⟩ P.aux_sym_8227 h.aux_sym_8488 h.aux_sym_5669
    (by rw [v2]; rfl) (by rw [v2]; exact h.aux_sym_4275) h.aux_sym_908 h.D1 rfl
    ((aux_lem_7407 h).aux_sym_60 (by simp only [aux_sym_25.i₁]; omega) (by omega) (by omega)) h.aux_sym_10143 h.aux_sym_2175 h.aux_sym_679 h.aux_sym_8011
    (fun x => ∏ g, E (x g)) (@CardSumProdStruct.loc V₁ (@aux_sym_267 V₁) _ _ _ _ hE)
  clear hS
  revert E'
  rw [v2]
  intro E' h_step_4308 h_step_2949 hS'
  let e : zmodDef (P.T₂ + P.l₂) × P.auxDef_4035 k ≃ (P.auxDef_4035 k × zmodDef P.T₂) × zmodDef P.l₂ :=
    { toFun := fun p => ((p.2, (ε₂.symm p.1).1), (ε₂.symm p.1).2)
      invFun := fun q => (ε₂ (q.1.2, q.2), q.1.1)
      left_inv := fun p => by simp
      right_inv := fun q => by simp }
  have hX : card (zmodDef (P.T₂ + P.l₂) × P.auxDef_4035 k) = P.aux_sym_5634 k := by simp [aux_sym_25.aux_sym_5634]
  have hN := card_lem_161 (Λ := P.Λ) e (f := fun x : zmodDef (P.T₂ + P.l₂) × P.auxDef_4035 k → F => ∏ g, E fun q => x (g, q)) hS'
    (fun b => by rw [hX]; exact h.aux_sym_8674 b) h.aux_sym_9829 h.aux_sym_3625
  let _ : Val := P.aux_sym_1603 k aux_sym_9236 φ
  have hR := card_lem_119 (T := P.T) (aux_sym_1473 := P.aux_sym_1473) (x := P.x₂) (Q := Fin P.W₀) hN h_step_4308 h.aux_sym_8380 (by simp) h.aux_sym_4710
    (by simpa using h.aux_sym_7571) h.aux_sym_1151 (by simpa [aux_sym_25.auxDef_13605] using h.aux_sym_10367)
  have h_step_2433 := hR.mono (c' := P.c + (P.aux_sym_8367 k + 0) * 2 ^ P.T + (0 + 0) * 2 ^ P.T) (by have := h.aux_sym_6715; simp only [add_zero, zero_mul]; omega) rfl
    (q := P.p₂ k) (by simp only [Fintype.card_fin, hX]; exact AuxNs6451.aux_lem_24997 _)
  have aux_sym_5952 : card (Fin P.W₀ × Fin (P.aux_sym_8227 false) ⊕ Fin P.aux_sym_1473 × Fin (P.aux_sym_8227 true)) = P.aux_sym_1169 := by simp [aux_sym_25.aux_sym_1169, aux_sym_25.aux_sym_8227]
  have hs : (P.aux_sym_2504 k).s = P.s := rfl
  have aux_sym_7610 : (P.p₂ k).cm = 0 := rfl
  have aux_sym_7299 := aux_sym_5799 (V := P.aux_sym_1603 k aux_sym_9236 φ) (aux_sym_2504 := P.aux_sym_2504 k) (T := P.T) (i := 1 + k.e * P.I₁ + j * P.k₁ k + k.e * P.I₂)
    (c := P.c + (P.aux_sym_8367 k + 0) * 2 ^ P.T + (0 + 0) * 2 ^ P.T + ((P.p₂ k).S + (P.p₂ k).cm) * 2 ^ P.T)
    (h := P.fld_1787) (D₁ := P.D₁) (m := P.auxDef_4821 k) (d := P.d) (k := P.aux_sym_2730) (W := P.W₃)
    (J := Fin P.W₀ × Fin (P.aux_sym_8227 false) ⊕ Fin P.aux_sym_1473 × Fin (P.aux_sym_8227 true)) (E := E')
    h_step_2949 h.aux_sym_1531 h.d1 h.d2 (fun j' hj' => (Val.aux_lem_4484 (Nat.zero_le _) (by omega)).mono Val.aux_lem_13619)
    (by
      show card (P.auxDef_9171 k) + (1 + k.e * P.I₁ + j * P.k₁ k + k.e * P.I₂ + 1) * (P.d + 1) + 3 ≤ P.aux_sym_2730
      have := h.d3
      have := Nat.mul_le_mul_right (P.d + 1) (show 1 + k.e * P.I₁ + j * P.k₁ k + k.e * P.I₂ + 1 ≤ P.aux_sym_10537 k + 1 by omega)
      omega)
    (by rw [aux_sym_5952]; exact h.aux_sym_5663) ((aux_lem_7407 h).aux_sym_60 (by simp only [aux_sym_25.i₁]; omega) (by omega) (by omega))
    (by have := h.aux_sym_6133; rw [aux_sym_5952, hs, aux_sym_7610]; simp only [add_zero, zero_add, zero_mul, add_mul] at *; omega)
  have h_step_38522 := (aux_sym_7299.mono le_rfl rfl (q := P.p₃) (by rw [aux_sym_5952]; exact AuxNs6451.aux_lem_24997 _)).both
    (k := auxDef_5452 (T := P.T) (J := Fin P.W₀ ⊕ Fin P.aux_sym_1473) (AuxStruct224 := Fin P.T ⊕ Fin P.T)
      (Kv := Fin (P.auxDef_13605 k) ⊕ (zmodDef (P.T₂ + P.l₂) × P.auxDef_4035 k))) (fun _ => AuxNs5954.aux_sym_294 _)
  have aux_sym_7472 := ((AuxStruct28.aux_decl_157 (prod_lem_43 (T := P.T) (Q := Fin P.W₀) (t := P.T₂ + P.l₂) E)).trans (h_step_2433.trans h_step_38522)).mono
    le_rfl (AuxNs6451.aux_eq_lem_1054 _) (AuxNs6451.aux_lem_6900 _)
  have hP : AuxStruct28 (P.aux_sym_2504 k) (1 + k.e * P.I₁ + j * P.k₁ k) P.c (P.pre k) _ _ := (AuxStruct28.aux_decl_157 (card_lem_88 (P.aux_sym_2235 k ε ψ cn) (prodDef_15 E))).trans (aux_sym_7472.both (k := auxDef_5452) (fun _ => AuxNs5954.aux_sym_294 _))
  have hpe : (P.pre k).aux_sym_2 = P.k₁ k := by show 0 + (k.e * P.I₂ + 1) = _; omega
  have c1 : card (P.aux_sym_2235 k ε ψ cn).aux_sym_8743 ≤ card P.aux_sym_5425 * card (P.auxDef_13422 k) + (P.π + (P.aux_sym_4644 + (P.aux_sym_9152 * 2 + P.aux_sym_4055))) := by simp
  have aux_sym_10146 : card (Fin (P.auxDef_13605 k) ⊕ (zmodDef (P.T₂ + P.l₂) × P.auxDef_4035 k)) ≤ P.aux_sym_2424 k := by
    rw [Fintype.card_sum, hX, Fintype.card_fin]; rfl
  have key := aux_lem_10765 (h := P.h) (r := P.r k aux_sym_9236) (i₂ := P.aux_sym_10537 k + 1) (q := P.aux_sym_3409 k aux_sym_9236) hP
    (fun _ => (AuxNs5954.aux_sym_294 _).mul ((AuxNs5954.aux_sym_294 _).mul (AuxNs5954.aux_decl_100 fun _ => AuxNs5954.aux_decl_100 fun _ => AuxNs5954.aux_sym_294 _)))
    (by rw [hpe]; omega) (fun i hi hr => aux_sym_1260 h X Y hK hφ c1 (by simp) aux_sym_10146 i hi hr)
  rw [hpe] at key
  exact key

end
end aux_sym_4249.AuxNs385
