module

public import Proofs.General.AuxLemmas299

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
  ⟨(LinearEquiv.ofFinrankEq (R := F) (zmodDef m × zmodDef l) (zmodDef (m + l)) (by simp)).toAddEquiv⟩

variable {k : aux_sym_584} {aux_sym_9236 : AuxStruct72} {P : aux_sym_25}
lemma aux_lem_7502 (h : aux_sym_5591 k aux_sym_9236 P) : (P.aux_sym_2504 k).Flat 1 (1 + k.e * P.I₁) P.fld_2249 :=
  ⟨le_rfl, by simpa [aux_sym_25.aux_sym_2504] using h.hH, fun j a b => by
    have b' : j < P.i₁ k := b
    simp only [aux_sym_25.aux_sym_2504]; rw [if_neg (by omega), if_pos b']⟩
lemma aux_lem_7407 (h : aux_sym_5591 k aux_sym_9236 P) : (P.aux_sym_2504 k).Flat (P.i₁ k) (P.aux_sym_10537 k) P.fld_1787 := by
  have a := h.hH; have b := h.HH
  refine ⟨by unfold aux_sym_25.i₁; omega, ?_, fun j a b => ?_⟩
  · simp only [aux_sym_25.aux_sym_2504]; split_ifs <;> omega
  · have : 1 ≤ P.i₁ k := by unfold aux_sym_25.i₁; omega
    simp only [aux_sym_25.aux_sym_2504]; rw [if_neg (by omega), if_neg (by omega), if_pos b]
lemma aux_lem_32110 (r) : (P.aux_sym_2504 k).Flat (P.aux_sym_10537 k + 1) r P.h := by
  have : P.i₁ k ≤ P.aux_sym_10537 k := Nat.le_add_right ..
  refine ⟨by omega, ?_, fun j a b => ?_⟩ <;> simp only [aux_sym_25.aux_sym_2504] <;> split_ifs <;> omega

lemma aux_sym_1260 (h : aux_sym_5591 k aux_sym_9236 P) (X : logDef_52 aux_sym_9236.x aux_sym_9236.C aux_sym_9236.C₂) (Y : AuxNs397 aux_sym_9236.e' aux_sym_9236.x aux_sym_9236.C aux_sym_9236.C₃) (hK : 0 < aux_sym_9236.K) {φ}
    (hφ : auxDef_6598 (aux_sym_9236.x + 1) aux_sym_9236.K P.C₀ P.C₀' aux_sym_9236.β P.n φ) {J₁ J₂ Kv : Type} [Fintype J₁] [Fintype J₂] [Fintype Kv]
    (h1 : card J₁ ≤ card P.aux_sym_5425 * card (P.auxDef_13422 k) + (P.π + (P.aux_sym_4644 + (P.aux_sym_9152 * 2 + P.aux_sym_4055)))) (h2 : card J₂ ≤ P.W₀ + P.aux_sym_1473)
    (h3 : card Kv ≤ P.aux_sym_2424 k) (i) (hi : P.aux_sym_10537 k + 1 ≤ i) (hr : i + (P.aux_sym_3409 k aux_sym_9236).aux_sym_2 ≤ P.r k aux_sym_9236) :
    @Box _ _ (P.aux_sym_1603 k aux_sym_9236 φ) (P.aux_sym_2504 k) P.h i (P.aux_sym_3409 k aux_sym_9236) _ (both
      (auxDef_5452 (T := P.T) (J := J₁) (AuxStruct224 := Fin P.T ⊕ Fin P.T) (Kv := zmodDef (P.l + 1)))
      (both (auxDef_5452 (J := J₂) (AuxStruct224 := Fin P.T ⊕ Fin P.T) (Kv := Kv))
        (prodDef_32 (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.aux_sym_2730))) (AuxStruct224 := Fin (P.aux_sym_2730 - 2)) (Kv := Fin 2)))) := by
  let _ := P.aux_sym_1603 k aux_sym_9236 φ
  have env : auxDef_835 (P.aux_sym_1603 k aux_sym_9236 φ) (P.aux_sym_2504 k) aux_sym_9236.x aux_sym_9236.C P.T P.h (P.aux_sym_10537 k + 1) (P.r k aux_sym_9236) P.v₀ aux_sym_9236.K P.n :=
    ⟨aux_lem_32110 _, h.aux_sym_647, h.aux_sym_8380, h.aux_sym_3929, h.aux_sym_3541, hK, _, _, _, φ, hφ, fun j a b =>
      (Val.aux_lem_4484 a b).mono Val.aux_lem_1442, h.aux_sym_3114, h.aux_sym_8301, h.aux_sym_651, h.aux_sym_6903⟩
  have e : (P.aux_sym_3409 k aux_sym_9236).aux_sym_2 = 3 * P.AuxNs34 + 0 + (3 * P.AuxNs34 + 0 + P.lam) := rfl
  have sp : ∀ {ι : Type} {J AuxStruct224 Kv : Type} (x : zmodDef P.T → J × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F), AuxNs5954 (auxDef_5452 x) :=
    fun x => AuxNs5954.aux_sym_294 _
  have sc : ∀ x, AuxNs5954 (prodDef_32 (T := P.T) (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.aux_sym_2730))) (AuxStruct224 := Fin (P.aux_sym_2730 - 2))
    (Kv := Fin 2) x) := fun x => AuxNs5954.aux_decl_100 fun _ => AuxNs5954.aux_decl_100 fun _ => AuxNs5954.aux_sym_294 _
  have aux_sym_8407 := X _ _ _ _ _ _ _ _ _ env i _ (P.T + P.T) _ P.v P.AuxNs34 hi (by omega) rfl h.aux_sym_1278 h.aux_sym_6117 h.aux_sym_6508 h.aux_sym_3861 h.aux_sym_3822
    J₁ (Fin P.T ⊕ Fin P.T) (zmodDef (P.l + 1)) h1 (by simp) (by simp)
  have aux_sym_6691 := X _ _ _ _ _ _ _ _ _ env (i + (3 * P.AuxNs34 + 0)) _ (P.T + P.T) _ P.v P.AuxNs34 (by omega) (by omega) rfl h.aux_sym_6916 h.aux_sym_7251
    h.aux_sym_5706 h.aux_sym_3861 h.aux_sym_3822 J₂ (Fin P.T ⊕ Fin P.T) Kv h2 (by simp) h3
  have aux_sym_5404 := Y _ _ _ _ _ _ _ _ _ env (i + (3 * P.AuxNs34 + 0) + (3 * P.AuxNs34 + 0)) P.W₃ P.aux_sym_2730 P.kt P.z P.lam P.v (by omega)
    (by omega) h.aux_sym_9650 h.aux_sym_2494 h.aux_sym_4752 h.aux_sym_7809 h.aux_sym_5396 h.aux_sym_4412 h.aux_sym_1153 h.aux_sym_3457 h.aux_sym_1140 (Fin P.W₃) (Fin (2 ^ (2 * P.aux_sym_2730)))
    (Fin (P.aux_sym_2730 - 2)) (Fin 2) (by simp) (by simp) (by have := h.aux_sym_10319; simp; omega)
  exact aux_sym_8407.both (aux_sym_6691.both aux_sym_5404 (sp (ι := Unit)) sc ((aux_lem_32110 (P.r k aux_sym_9236)).aux_sym_60 (by omega) (by omega) (by
    change _ + (3 * P.AuxNs34 + 0 + P.lam) ≤ _; omega))) (sp (ι := Unit)) (fun x => (sp (ι := Unit) _).mul (sc _))
    ((aux_lem_32110 (P.r k aux_sym_9236)).aux_sym_60 hi (by omega) hr)

lemma aux_decl_89 (h : aux_sym_5591 k aux_sym_9236 P) (L : AuxNs345 k.a k.e k.K k.n₀) (X : logDef_52 aux_sym_9236.x aux_sym_9236.C aux_sym_9236.C₂) (Y : AuxNs397 aux_sym_9236.e' aux_sym_9236.x aux_sym_9236.C aux_sym_9236.C₃)
    (hK : 0 < aux_sym_9236.K) {φ} (hφ : auxDef_6598 (aux_sym_9236.x + 1) aux_sym_9236.K P.C₀ P.C₀' aux_sym_9236.β P.n φ) {V₁ : Val} {E : (P.auxDef_4035 k → F) → aux_sym_7418}
    (v1 : V₁.AuxNs149 P.D₁ 0 (1 + k.e * P.I₁)) (v2 : V₁.a = P.α k) (v3 : card V₁.aux_sym_2849 ≤ 2 * (k.e * P.I₁))
    (hE : @aux_sym_5976 V₁ _ (P.y₂ k) E) (ε ψ cn) (j : Fin (P.H + 1)) :
    @auxDef_4204 (P.aux_sym_1603 k aux_sym_9236 φ) (P.aux_sym_2504 k) (P.aux_sym_2235 k ε ψ cn) E P.h (1 + k.e * P.I₁ + j * P.k₁ k) (P.k₁ k) P.c
      ((P.pre k).S + (P.pre k).cm) (P.aux_sym_10537 k + 1) (P.r k aux_sym_9236) (P.p k aux_sym_9236) := by
  obtain ⟨ε₂⟩ := aux_lem_23239 P.T₂ P.l₂
  have aux_sym_7353 : P.i₁ k + j * P.k₁ k + P.k₁ k ≤ P.aux_sym_10537 k := by
    have := Nat.mul_le_mul_right (P.k₁ k) (show j.1 + 1 ≤ P.H + 1 from j.2)
    unfold aux_sym_25.aux_sym_10537; linarith
  have e1 : P.k₁ k = k.e * P.I₂ + 1 := rfl
  have e2 : P.i₁ k = 1 + k.e * P.I₁ := rfl
  obtain ⟨V₂, E', -, -, -, aux_sym_3055, aux_sym_2416, -, aux_sym_9490⟩ := L V₁ P.D₁ (P.i₁ k + j * P.k₁ k) P.l₂ P.I₂ P.aux_sym_1212 P.fld_1923 P.aux_sym_7974
    (k.a * P.I₂ + 1) P.γ₂ P.fld_2379 (v1.mono le_rfl le_rfl (by omega)) h.aux_sym_7635 (v2 ▸ h.aux_sym_4725) h.aux_sym_5959 h.aux_sym_6145 h.aux_sym_8537 h.aux_sym_9517 h.aux_sym_8646 h.aux_sym_8364 h.aux_sym_3762
    h.aux_sym_9909 le_rfl (lt_of_le_of_lt (by rw [card_eq_lem_166, v2]; gcongr) h.aux_sym_2429)
  have s1 := aux_sym_9490 P.T₂ _ (P.y₂ k) _ P.σ₃ ε₂ (P.auxDef_4035 k) ⟨P.aux_sym_2504 k, P.fld_1787, P.i₁ k + j * P.k₁ k, P.W₀ * 2 ^ P.T, P.c₂, P.σ₂⟩
    P.aux_sym_8227 h.aux_sym_8488 h.aux_sym_5669 (show P.n₂ k = _ by rw [v2]; rfl) (v2 ▸ h.aux_sym_4275) h.aux_sym_908 h.D1 rfl ((aux_lem_7407 h).aux_sym_60 (by omega) (by omega) (by omega))
    h.aux_sym_10143 h.aux_sym_2175 h.aux_sym_679 h.aux_sym_8011 _ (@CardSumProdStruct.loc V₁ (@aux_sym_267 V₁) _ _ _ _ hE)
  clear aux_sym_9490
  revert E'
  rw [v2]
  intro E' aux_sym_3055 aux_sym_2416 s1
  let _ := P.aux_sym_1603 k aux_sym_9236 φ
  have aux_sym_822 : card (zmodDef (P.T₂ + P.l₂) × P.auxDef_4035 k) = P.aux_sym_5634 k := by simp [aux_sym_25.aux_sym_5634]
  have s2 := card_lem_161 (X := zmodDef (P.T₂ + P.l₂) × P.auxDef_4035 k) (f := fun x => ∏ g, E fun i => x (g, i))
    ⟨fun p => ((p.2, (ε₂.symm p.1).1), (ε₂.symm p.1).2), fun p => (ε₂ (p.1.2, p.2), p.1.1), fun p => by simp,
      fun p => by simp⟩ s1 (aux_sym_822 ▸ h.aux_sym_8674) h.aux_sym_9829 h.aux_sym_3625
  have aux_sym_7098 := card_lem_119 (T := P.T) (Q := Fin P.W₀) s2 aux_sym_3055 h.aux_sym_8380 (by simp) h.aux_sym_4710 (by simpa using h.aux_sym_7571) h.aux_sym_1151
    (by simpa [aux_sym_25.auxDef_13605] using h.aux_sym_10367)
  have aux_sym_2291 : card (Fin P.W₀ × Fin (P.aux_sym_8227 false) ⊕ Fin P.aux_sym_1473 × Fin (P.aux_sym_8227 true)) = P.aux_sym_1169 := by simp [aux_sym_25.aux_sym_1169, aux_sym_25.aux_sym_8227]
  have aux_sym_9858 := aux_sym_5799 (aux_sym_2504 := P.aux_sym_2504 k) (T := P.T) (W := P.W₃) (k := P.aux_sym_2730)
    (J := Fin P.W₀ × Fin (P.aux_sym_8227 false) ⊕ Fin P.aux_sym_1473 × Fin (P.aux_sym_8227 true))
    (c := P.c + (P.aux_sym_8367 k + (P.p₂ k).S) * 2 ^ P.T) aux_sym_2416 h.aux_sym_1531 h.d1 h.d2
    (fun i hi => (Val.aux_lem_4484 i.zero_le (by omega)).mono Val.aux_lem_13619)
    (le_trans (by gcongr; omega) h.d3) (aux_sym_2291 ▸ h.aux_sym_5663) ((aux_lem_7407 h).aux_sym_60 (by omega) (by omega) (by omega)) (aux_sym_2291 ▸ h.aux_sym_6133)
  rw [aux_sym_822, Fintype.card_fin] at aux_sym_7098
  rw [aux_sym_2291] at aux_sym_9858
  have aux_sym_4813 : AuxStruct28 (P.aux_sym_2504 k) (P.i₁ k + j * P.k₁ k) (P.c + P.aux_sym_8367 k * 2 ^ P.T) (P.p₂ k + P.p₃) (prodDef_15 (J := P.aux_sym_5425) E) _ :=
    ((AuxStruct28.aux_decl_157 (prod_lem_43 E)).trans ((((aux_sym_7098.mono (q := P.p₂ k) h.aux_sym_6715 rfl ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩).trans
      ((aux_sym_9858.both fun _ => AuxNs5954.aux_sym_294 _).mono (q := P.p₃) (by simp [aux_sym_25.p₂, add_mul, add_assoc]) rfl
      ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩))).mono (by simp) rfl ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩)).mono
      le_rfl (Nat.zero_add _) ⟨(Nat.zero_add _).le, (Nat.zero_add _).le, (Nat.zero_add _).le, (Nat.zero_add _).le,
      (Nat.zero_add _).le⟩
  have aux_sym_2697 : AuxStruct28 (P.aux_sym_2504 k) (P.i₁ k + j * P.k₁ k) P.c (P.pre k) ((P.aux_sym_2235 k ε ψ cn).aux_decl_164 (prodDef_15 E)) _ :=
    (AuxStruct28.aux_decl_157 (card_lem_88 (P.aux_sym_2235 k ε ψ cn) _)).trans (aux_sym_4813.both fun _ => AuxNs5954.aux_sym_294 _)
  have aux_sym_7858 : (P.pre k).aux_sym_2 = P.k₁ k := Nat.zero_add _
  have := aux_lem_10765 (h := P.h) (i₂ := P.aux_sym_10537 k + 1) (r := P.r k aux_sym_9236) aux_sym_2697 (fun x => (AuxNs5954.aux_sym_294 _).mul ((AuxNs5954.aux_sym_294 _).mul
    (AuxNs5954.aux_decl_100 fun _ => AuxNs5954.aux_decl_100 fun _ => AuxNs5954.aux_sym_294 _))) (by omega) fun i a b =>
    aux_sym_1260 h X Y hK hφ (by simp) (by simp) (by rw [Fintype.card_sum, Fintype.card_fin, aux_sym_822]; rfl) i a b
  rwa [aux_sym_7858] at this

end
end aux_sym_4249.AuxNs385
