module

public import Proofs.Matrix.MatrixSubmoduleLinearMapLe3
public import Proofs.Finset.FinsetCardOptionDefs2

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs3990
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Fintype (card)
noncomputable section
variable {𝓛 : aux_sym_4874}

lemma card_eq_lem_198 : card 𝓛.aux_sym_4990 = 2 ^ (card 𝓛.aux_sym_4462 * 2 ^ 𝓛.l * 2 ^ 𝓛.T) := by
  simp [pow_mul]

lemma card_eq_lem_193 : card 𝓛.aux_sym_1905 = 2 ^ ((𝓛.k₀ + card 𝓛.auxDef_12035 * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) := by
  simp [pow_mul]

lemma card_le_lem_42 {D aux_sym_4542 : ℕ} {E : (𝓛.aux_sym_1456 → F) → aux_sym_7418} (hE : ∀ z, aux_sym_2804 D (E z) ≤ 2 ^ aux_sym_4542) (x : zmodDef 𝓛.T → 𝓛.aux_sym_8690 → F) :
    aux_sym_2804 D (𝓛.aux_decl_164 (prodDef_15 E) x) ≤ 2 ^ (card 𝓛.aux_sym_5425 * (card 𝓛.aux_sym_9112 * 2 ^ (𝓛.l + 1) + aux_sym_4542) * 2 ^ 𝓛.T) := by
  have hc : card (zmodDef 𝓛.T → (𝓛.aux_sym_5425 × 𝓛.aux_sym_9112) × zmodDef (𝓛.l + 1) → F) ≤
      2 ^ (card 𝓛.aux_sym_5425 * card 𝓛.aux_sym_9112 * 2 ^ (𝓛.l + 1) * 2 ^ 𝓛.T) := by simp [pow_mul]
  refine aux_le_lem_7731 (sum_le_of_card_lem_11 hc fun sl => aux_le_lem_2103 (a := 0) (aux_le_lem_4156 (AuxNs5954.aux_sym_294 _))
    (aux_le_lem_2103 (a := 0) (aux_le_lem_4156 (AuxNs5954.aux_sym_294 _))
      (card_prod_le_lem fun g => card_prod_le_lem fun j => hE _))) (le_of_eq ?_)
  simp only [Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin]
  ring

lemma aux_lem_22390 {i : ℕ} {E : (𝓛.aux_sym_1456 → F) → aux_sym_7418} (hE : ∀ z, AuxNs6840 0 i (E z)) (x : zmodDef 𝓛.T → 𝓛.aux_sym_8690 → F) :
    AuxNs6840 0 i (𝓛.aux_decl_164 (prodDef_15 E) x) :=
  AuxNs6840.aux_sym_39 fun _ _ => (AuxNs5954.aux_sym_294 _).aux_sym_2.mul ((AuxNs5954.aux_sym_294 _).aux_sym_2.mul (AuxNs6840.aux_decl_100 fun _ _ => AuxNs6840.aux_decl_100 fun _ _ => hE _))

abbrev AuxNs66 (𝓛 : aux_sym_4874) :=
  Fin (𝓛.H + 1) → (zmodDef 𝓛.T → 𝓛.aux_sym_8690 → F) → (zmodDef 𝓛.T → 𝓛.aux_sym_6941 → F) → (zmodDef 𝓛.T → 𝓛.aux_sym_6941 → F) → aux_sym_7418

variable {x : ℕ} (P : AuxNs405 𝓛 x) (w : zmodDef 𝓛.T × Fin 𝓛.aux_sym_4055 → aux_sym_7815 (𝓛.l + 1)) (h : ℕ)

def auxDef_3748 (γ : 𝓛.aux_sym_1905) (x s : 𝓛.aux_sym_4990) : aux_sym_7418 := aux_decl_134 h * (aux_sym_294 (P.good fun g k => γ g (.inl k)) *
  ((P.aux_sym_8509 fun g k => γ g (.inl k)).auxDef_12734 γ w * (P.aux_sym_8509 fun g k => γ g (.inl k)).auxDef_8937 0 γ x s))
def auxDef_10881 (γ : 𝓛.aux_sym_1905) (x s : 𝓛.aux_sym_4990) : aux_sym_7418 := (P.aux_sym_8509 fun g k => γ g (.inl k)).auxDef_8937 1 γ x s

lemma aux_lem_11447 (aux_sym_9224 : AuxNs66 𝓛) (xl aux_sym_9032 : 𝓛.aux_sym_4990) : aux_decl_134 h * P.aux_sym_198 w aux_sym_9224 xl aux_sym_9032 =
    aux_sym_215 𝓛.aux_sym_10196 (auxDef_3748 P w h) (auxDef_10881 P) (fun c z => aux_sym_9224 c ((P.aux_sym_8509 fun g k => z.1 g (.inl k)).aux_sym_3836 c z)) xl aux_sym_9032 :=
  aux_eq_lem_15634 ..

lemma aux_lem_16554 (γ : 𝓛.aux_sym_1905) (x s : 𝓛.aux_sym_4990) : AuxNs5954 (auxDef_10881 P γ x s) := AuxNs5954.aux_sym_294 _

lemma aux_lem_8009 {i : ℕ} (hi : 1 ≤ i) (γ : 𝓛.aux_sym_1905) (x s : 𝓛.aux_sym_4990) : AuxNs6840 0 i (auxDef_3748 P w h γ x s) :=
  ((aux_lem_6648 h).mono le_rfl hi).mul ((AuxNs5954.aux_sym_294 _).mul ((AuxNs5954.aux_sym_294 _).mul (AuxNs5954.aux_sym_294 _))).aux_sym_2

lemma aux_le_lem_3186 {D m : ℕ} (hD : 0 < D) (hm : h / D + 1 ≤ m) (γ : 𝓛.aux_sym_1905) (x s : 𝓛.aux_sym_4990) :
    aux_sym_2804 D (auxDef_3748 P w h γ x s) ≤ 2 ^ m :=
  aux_le_lem_9868 (aux_le_lem_7731 (aux_le_lem_1133 hD h) hm) ((AuxNs5954.aux_sym_294 _).mul ((AuxNs5954.aux_sym_294 _).mul (AuxNs5954.aux_sym_294 _)))

variable {aux_sym_2504 : Frame} {i k c m g r : ℕ} {aux_sym_9224 h_step_11089 : AuxNs66 𝓛}

lemma card_lem_36 (H : ∀ j, aux_sym_4500 aux_sym_2504 h (i + j.1 * k) k c (aux_sym_9224 j) (h_step_11089 j)) (hi : 1 ≤ i) (hr : i + (𝓛.H + 1) * k ≤ r)
    (e : ∀ j z a b, AuxNs6840 0 i (aux_sym_9224 j z a b)) (e' : ∀ j z a b, AuxNs6840 0 (i + j.1 * k + k) (h_step_11089 j z a b))
    (n : ∀ j z a b, aux_sym_2804 aux_sym_2504.D (aux_sym_9224 j z a b) ≤ 2 ^ m) (n' : ∀ j z a b, aux_sym_2804 aux_sym_2504.D (h_step_11089 j z a b) ≤ 2 ^ m)
    (hm : h / aux_sym_2504.D + 1 ≤ m) (hΓ : card 𝓛.aux_sym_1905 ≤ 2 ^ g) (hS : card 𝓛.aux_sym_4990 ≤ 2 ^ g) (hc : (𝓛.H + 3) * (g + m) ≤ c) :
    aux_sym_7087 aux_sym_2504.s h ((𝓛.H + 1) * k) (((𝓛.H + 1) * k : ℕ) * (aux_sym_2504.ρ h r * card 𝓛.aux_sym_1905 * card 𝓛.aux_sym_4990 / 2 ^ aux_sym_2504.Δ))
      (fun xl aux_sym_9032 => aux_sym_4773 aux_sym_2504.H i (aux_decl_134 h * P.aux_sym_198 w aux_sym_9224 xl aux_sym_9032))
      fun xl aux_sym_9032 => aux_sym_4773 aux_sym_2504.H (i + (𝓛.H + 1) * k) (aux_decl_134 h * P.aux_sym_198 w h_step_11089 xl aux_sym_9032) := by
  simp only [aux_lem_11447]
  obtain ⟨aux_sym_9049, d1, d2⟩ := card_lem_115 𝓛.aux_sym_10196 (auxDef_3748 P w h) (auxDef_10881 P) _ _
    (fun j => aux_lem_21424 (H j) fun z : 𝓛.aux_sym_1905 × 𝓛.auxDef_8529 × 𝓛.auxDef_8529 => (P.aux_sym_8509 fun g k => z.1 g (.inl k)).aux_sym_3836 j z)
    (aux_lem_8009 P w h hi) (fun _ _ _ => (aux_lem_16554 ..).aux_sym_2) (fun _ _ _ _ => e _ _ _ _)
    (fun _ _ _ _ => (e' _ _ _ _).mono le_rfl (le_of_eq (by ring))) (aux_le_lem_3186 P w h aux_sym_2504.aux_sym_10774 hm)
    (fun _ _ _ => aux_le_lem_4156 (aux_lem_16554 ..)) (fun _ _ _ _ => n _ _ _ _) (fun _ _ _ _ => n' _ _ _ _) hΓ hS hc
  refine ⟨aux_sym_9049, d1.trans ?_, d2⟩
  rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc, Nat.cast_mul]
  gcongr
  exact aux_le_lem_4595 aux_sym_2504 h hr

lemma of_card_lem_19 (hi : 1 ≤ i) (e : ∀ j z a b, AuxNs6840 0 i (aux_sym_9224 j z a b)) (n : ∀ j z a b, aux_sym_2804 aux_sym_2504.D (aux_sym_9224 j z a b) ≤ 2 ^ m)
    (hm : h / aux_sym_2504.D + 1 ≤ m) (hΓ : card 𝓛.aux_sym_1905 ≤ 2 ^ g) (hS : card 𝓛.aux_sym_4990 ≤ 2 ^ g)
    (hc : (𝓛.H + 3) * (g + m) + aux_sym_2504.s ≤ aux_sym_2504.H i) (xl aux_sym_9032 : 𝓛.aux_sym_4990) :
    AuxNs1940 (1 / 2 ^ aux_sym_2504.s) (aux_sym_4773 aux_sym_2504.H i (aux_decl_134 h * P.aux_sym_198 w aux_sym_9224 xl aux_sym_9032))
      (aux_sym_4773 aux_sym_2504.H (i + 1) (aux_decl_134 h * P.aux_sym_198 w aux_sym_9224 xl aux_sym_9032)) := by
  rw [aux_lem_11447]
  exact trunc ((aux_lem_10358 _ (aux_lem_8009 P w h hi) (fun _ _ _ => (aux_lem_16554 ..).aux_sym_2) (fun _ _ _ _ => e _ _ _ _)
    xl aux_sym_9032).mono le_rfl i.le_succ) (le_of_card_lem_3 _ (aux_le_lem_3186 P w h aux_sym_2504.aux_sym_10774 hm)
    (fun _ _ _ => aux_le_lem_4156 (aux_lem_16554 ..)) (fun _ _ _ _ => n _ _ _ _) hΓ hS xl aux_sym_9032) hc

end
end aux_sym_4249.AuxNs385.AuxNs3990
