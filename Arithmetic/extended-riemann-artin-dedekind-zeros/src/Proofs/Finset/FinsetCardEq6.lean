module
public import Proofs.Matrix.MatrixSubmoduleLinearMapLe6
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
  simp [aux_sym_4874.aux_sym_4990, pow_mul]

lemma card_eq_lem_193 : card 𝓛.aux_sym_1905 = 2 ^ ((𝓛.k₀ + card 𝓛.auxDef_12035 * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) := by
  simp [aux_sym_4874.aux_sym_1905, pow_mul]

lemma card_le_lem_42 {D aux_sym_4542 : ℕ} {E : (𝓛.aux_sym_1456 → F) → aux_sym_7418} (hE : ∀ z, aux_sym_2804 D (E z) ≤ 2 ^ aux_sym_4542) (x : zmodDef 𝓛.T → 𝓛.aux_sym_8690 → F) :
    aux_sym_2804 D (𝓛.aux_decl_164 (prodDef_15 E) x) ≤ 2 ^ (card 𝓛.aux_sym_5425 * (card 𝓛.aux_sym_9112 * 2 ^ (𝓛.l + 1) + aux_sym_4542) * 2 ^ 𝓛.T) := by
  have hB : card (zmodDef 𝓛.T) = 2 ^ 𝓛.T := by simp
  have e : card 𝓛.aux_sym_5425 * (card 𝓛.aux_sym_9112 * 2 ^ (𝓛.l + 1) + aux_sym_4542) * 2 ^ 𝓛.T =
      card 𝓛.aux_sym_5425 * card 𝓛.aux_sym_9112 * 2 ^ (𝓛.l + 1) * 2 ^ 𝓛.T + card (zmodDef 𝓛.T) * (card 𝓛.aux_sym_5425 * aux_sym_4542) := by
    rw [hB]; ring
  rw [e]
  unfold aux_sym_4874.aux_decl_164
  refine sum_le_of_card_lem_11 (by simp [pow_mul]) fun sl => ?_
  rw [← mul_assoc, mul_comm]
  unfold prodDef_15
  refine aux_le_lem_9868 (card_prod_le_lem fun g => card_prod_le_lem fun j => hE _) ((AuxNs5954.aux_sym_294 _).mul ?_)
  unfold auxDef_5452 aux_sym_7730
  exact AuxNs5954.aux_sym_294 _

lemma aux_lem_22390 {i : ℕ} {E : (𝓛.aux_sym_1456 → F) → aux_sym_7418} (hE : ∀ z, AuxNs6840 0 i (E z)) (x : zmodDef 𝓛.T → 𝓛.aux_sym_8690 → F) :
    AuxNs6840 0 i (𝓛.aux_decl_164 (prodDef_15 E) x) := by
  refine AuxNs6840.aux_sym_39 fun sl _ => (AuxNs5954.aux_sym_294 _).aux_sym_2.mul ((AuxNs5954.aux_sym_294 _).aux_sym_2.mul ?_)
  exact AuxNs6840.aux_decl_100 fun g _ => AuxNs6840.aux_decl_100 fun j _ => hE _

abbrev AuxNs66 (𝓛 : aux_sym_4874) :=
  Fin (𝓛.H + 1) → (zmodDef 𝓛.T → 𝓛.aux_sym_8690 → F) → (zmodDef 𝓛.T → 𝓛.aux_sym_6941 → F) → (zmodDef 𝓛.T → 𝓛.aux_sym_6941 → F) → aux_sym_7418

variable {x : ℕ} (P : AuxNs405 𝓛 x) (w : zmodDef 𝓛.T × Fin 𝓛.aux_sym_4055 → aux_sym_7815 (𝓛.l + 1)) (h : ℕ)

def auxDef_3748 (γ : 𝓛.aux_sym_1905) (x s : 𝓛.aux_sym_4990) : aux_sym_7418 := aux_decl_134 h * (aux_sym_294 (P.good fun g k => γ g (.inl k)) *
  ((P.aux_sym_8509 fun g k => γ g (.inl k)).auxDef_12734 γ w * (P.aux_sym_8509 fun g k => γ g (.inl k)).auxDef_8937 0 γ x s))
def auxDef_10881 (γ : 𝓛.aux_sym_1905) (x s : 𝓛.aux_sym_4990) : aux_sym_7418 := (P.aux_sym_8509 fun g k => γ g (.inl k)).auxDef_8937 1 γ x s

lemma aux_lem_11447 (aux_sym_9224 : AuxNs66 𝓛) (xl aux_sym_9032 : 𝓛.aux_sym_4990) : aux_decl_134 h * P.aux_sym_198 w aux_sym_9224 xl aux_sym_9032 =
    aux_sym_215 𝓛.aux_sym_10196 (auxDef_3748 P w h) (auxDef_10881 P) (fun c z => aux_sym_9224 c ((P.aux_sym_8509 fun g k => z.1 g (.inl k)).aux_sym_3836 c z)) xl aux_sym_9032 :=
  aux_eq_lem_15634 _ _ _ _

lemma aux_lem_16554 (γ : 𝓛.aux_sym_1905) (x s : 𝓛.aux_sym_4990) : AuxNs5954 (auxDef_10881 P γ x s) := AuxNs5954.aux_sym_294 _

lemma aux_lem_8009 {i : ℕ} (hi : 1 ≤ i) (γ : 𝓛.aux_sym_1905) (x s : 𝓛.aux_sym_4990) : AuxNs6840 0 i (auxDef_3748 P w h γ x s) :=
  ((aux_lem_6648 h).mono le_rfl hi).mul ((AuxNs5954.aux_sym_294 _).mul ((AuxNs5954.aux_sym_294 _).mul (AuxNs5954.aux_sym_294 _))).aux_sym_2

lemma aux_le_lem_3186 {D m : ℕ} (hD : 0 < D) (hm : h / D + 1 ≤ m) (γ : 𝓛.aux_sym_1905) (x s : 𝓛.aux_sym_4990) :
    aux_sym_2804 D (auxDef_3748 P w h γ x s) ≤ 2 ^ m :=
  aux_le_lem_7731 (aux_le_lem_9868 (aux_le_lem_1133 hD h) ((AuxNs5954.aux_sym_294 _).mul ((AuxNs5954.aux_sym_294 _).mul (AuxNs5954.aux_sym_294 _)))) hm

variable {aux_sym_2504 : Frame} {i k c m g r : ℕ} {aux_sym_9224 h_step_11089 : AuxNs66 𝓛}

lemma card_lem_36 (H : ∀ j, aux_sym_4500 aux_sym_2504 h (i + j.1 * k) k c (aux_sym_9224 j) (h_step_11089 j)) (hi : 1 ≤ i) (hr : i + (𝓛.H + 1) * k ≤ r)
    (e : ∀ j z a b, AuxNs6840 0 i (aux_sym_9224 j z a b)) (e' : ∀ j z a b, AuxNs6840 0 (i + j.1 * k + k) (h_step_11089 j z a b))
    (n : ∀ j z a b, aux_sym_2804 aux_sym_2504.D (aux_sym_9224 j z a b) ≤ 2 ^ m) (n' : ∀ j z a b, aux_sym_2804 aux_sym_2504.D (h_step_11089 j z a b) ≤ 2 ^ m)
    (hm : h / aux_sym_2504.D + 1 ≤ m) (hΓ : card 𝓛.aux_sym_1905 ≤ 2 ^ g) (hS : card 𝓛.aux_sym_4990 ≤ 2 ^ g) (hc : (𝓛.H + 3) * (g + m) ≤ c) :
    aux_sym_7087 aux_sym_2504.s h ((𝓛.H + 1) * k) (((𝓛.H + 1) * k : ℕ) * (aux_sym_2504.ρ h r * card 𝓛.aux_sym_1905 * card 𝓛.aux_sym_4990 / 2 ^ aux_sym_2504.Δ))
      (fun xl aux_sym_9032 => aux_sym_4773 aux_sym_2504.H i (aux_decl_134 h * P.aux_sym_198 w aux_sym_9224 xl aux_sym_9032))
      fun xl aux_sym_9032 => aux_sym_4773 aux_sym_2504.H (i + (𝓛.H + 1) * k) (aux_decl_134 h * P.aux_sym_198 w h_step_11089 xl aux_sym_9032) := by
  have L := card_lem_115 (aux_sym_2504 := aux_sym_2504) (h := h) (i := i) (k := k) (c := c) (m := m) (g := g) (Γ := 𝓛.aux_sym_1905) (aux_sym_1614 := 𝓛.aux_sym_4990)
    (aux_sym_9040 := 𝓛.aux_sym_4990) 𝓛.aux_sym_10196 (auxDef_3748 P w h) (auxDef_10881 P)
    (fun j (z : 𝓛.aux_sym_1905 × 𝓛.auxDef_8529 × 𝓛.auxDef_8529) => aux_sym_9224 j ((P.aux_sym_8509 fun g' k' => z.1 g' (.inl k')).aux_sym_3836 j z))
    (fun j (z : 𝓛.aux_sym_1905 × 𝓛.auxDef_8529 × 𝓛.auxDef_8529) => h_step_11089 j ((P.aux_sym_8509 fun g' k' => z.1 g' (.inl k')).aux_sym_3836 j z))
    (fun j => aux_lem_21424 (Z' := 𝓛.aux_sym_1905 × 𝓛.auxDef_8529 × 𝓛.auxDef_8529) (H j) fun z => (P.aux_sym_8509 fun g' k' => z.1 g' (.inl k')).aux_sym_3836 j z)
    (aux_lem_8009 P w h hi) (fun γ x s => (aux_lem_16554 P γ x s).aux_sym_2) (fun j z a b => e j _ a b)
    (fun j z a b => by rw [show i + (j.1 + 1) * k = i + j.1 * k + k by ring]; exact e' j _ a b)
    (aux_le_lem_3186 P w h aux_sym_2504.aux_sym_10774 hm) (fun γ x s => aux_le_lem_4156 (aux_lem_16554 P γ x s))
    (fun j z a b => n j _ a b) (fun j z a b => n' j _ a b) hΓ hS (le_trans (le_of_eq (by ring)) hc)
  refine (L.congr (fun xl aux_sym_9032 => by rw [aux_lem_11447]) fun xl aux_sym_9032 => by rw [aux_lem_11447]).mono ?_
  have hρ := aux_le_lem_4595 aux_sym_2504 h (show i + (𝓛.H + 1) * k ≤ r from hr)
  rw [mul_div_assoc']
  push_cast
  simp only [mul_assoc]
  gcongr

lemma of_card_lem_19 (hi : 1 ≤ i) (e : ∀ j z a b, AuxNs6840 0 i (aux_sym_9224 j z a b)) (n : ∀ j z a b, aux_sym_2804 aux_sym_2504.D (aux_sym_9224 j z a b) ≤ 2 ^ m)
    (hm : h / aux_sym_2504.D + 1 ≤ m) (hΓ : card 𝓛.aux_sym_1905 ≤ 2 ^ g) (hS : card 𝓛.aux_sym_4990 ≤ 2 ^ g)
    (hc : (𝓛.H + 3) * (g + m) + aux_sym_2504.s ≤ aux_sym_2504.H i) (xl aux_sym_9032 : 𝓛.aux_sym_4990) :
    AuxNs1940 (1 / 2 ^ aux_sym_2504.s) (aux_sym_4773 aux_sym_2504.H i (aux_decl_134 h * P.aux_sym_198 w aux_sym_9224 xl aux_sym_9032))
      (aux_sym_4773 aux_sym_2504.H (i + 1) (aux_decl_134 h * P.aux_sym_198 w aux_sym_9224 xl aux_sym_9032)) := by
  rw [aux_lem_11447]
  have ce : ∀ (j : Fin (𝓛.H + 1)) (z : 𝓛.aux_sym_1905 × 𝓛.auxDef_8529 × 𝓛.auxDef_8529) a b,
      AuxNs6840 0 (i + 1) (aux_sym_9224 j ((P.aux_sym_8509 fun g' k' => z.1 g' (.inl k')).aux_sym_3836 j z) a b) :=
    fun j z a b => (e j _ a b).mono le_rfl (by omega)
  have cn : ∀ (j : Fin (𝓛.H + 1)) (z : 𝓛.aux_sym_1905 × 𝓛.auxDef_8529 × 𝓛.auxDef_8529) a b,
      aux_sym_2804 aux_sym_2504.D (aux_sym_9224 j ((P.aux_sym_8509 fun g' k' => z.1 g' (.inl k')).aux_sym_3836 j z) a b) ≤ 2 ^ m :=
    fun j z a b => n j _ a b
  exact trunc (aux_lem_10358 𝓛.aux_sym_10196 (aux_lem_8009 P w h (by omega)) (fun γ x s => (aux_lem_16554 P γ x s).aux_sym_2) ce _ _)
    (le_of_card_lem_3 𝓛.aux_sym_10196 (aux_le_lem_3186 P w h aux_sym_2504.aux_sym_10774 hm) (fun γ x s => aux_le_lem_4156 (aux_lem_16554 P γ x s))
      cn hΓ hS _ _) (le_trans (le_of_eq (by ring)) hc)

end
end aux_sym_4249.AuxNs385.AuxNs3990
