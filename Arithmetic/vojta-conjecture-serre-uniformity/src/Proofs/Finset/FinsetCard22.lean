module
public import Proofs.WittVector.WittNumberFieldPlace

@[expose] public section

namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_5167.V.aux_sym_286
open Fintype (card)

namespace AuxNs2357

def auxDef_2187 {Φ B : Type} {s : ℕ} (x : B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ) : aux_sym_371 Φ B s :=
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩

def finsetDef_95 (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ) : Finset (B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ Fintype.piFinset (fun _ => Finset.Icc (-(g : ℤ)) g) ×ˢ
    Finset.range (g + 1) ×ˢ Finset.range (g + 1)

theorem aux_subset_lem_176 (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ) :
    {κ : aux_sym_371 Φ B s | auxDef_3393 g κ} ⊆ auxDef_2187 '' (finsetDef_95 Φ B s g : Set (B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ)) := by
  intro κ hκ
  obtain ⟨he, hN⟩ := hκ
  refine ⟨(κ.frame, κ.top, κ.side, κ.e, κ.ε, κ.N), ?_, rfl⟩
  simp only [finsetDef_95, Finset.coe_product, Set.mem_prod, Finset.coe_univ, Set.mem_univ, Finset.coe_range,
    Set.mem_Iio, Fintype.coe_piFinset, Set.mem_pi, Finset.coe_Icc, Set.mem_Icc, true_and]
  refine ⟨fun i _ => ?_, by omega, by omega⟩
  have := he i
  omega

theorem card_lem (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ) :
    (finsetDef_95 Φ B s g).card = card B * (card Φ * (2 * ((2 * g + 1) ^ s * ((g + 1) * (g + 1))))) := by
  have hI : (Finset.Icc (-(g : ℤ)) g).card = 2 * g + 1 := by
    rw [Int.card_Icc]; omega
  simp [finsetDef_95, Finset.card_product, Fintype.card_piFinset, hI]

theorem card_le_lem_53 (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ) (h : s + card Φ + card B ≤ g) :
    (finsetDef_95 Φ B s g).card ≤ (g + 2) ^ (2 * g + 5) := by
  rw [card_lem]
  have h1 : 2 * g + 1 ≤ (g + 2) ^ 2 := by nlinarith
  have h2 : (2 * g + 1) ^ s ≤ (g + 2) ^ (2 * g) := by
    calc (2 * g + 1) ^ s ≤ ((g + 2) ^ 2) ^ s := Nat.pow_le_pow_left h1 s
      _ = (g + 2) ^ (2 * s) := by rw [← pow_mul, mul_comm]
      _ ≤ (g + 2) ^ (2 * g) := Nat.pow_le_pow_right (by omega) (by omega)
  calc card B * (card Φ * (2 * ((2 * g + 1) ^ s * ((g + 1) * (g + 1)))))
      ≤ (g + 2) * ((g + 2) * ((g + 2) * ((g + 2) ^ (2 * g) * ((g + 2) * (g + 2))))) := by
        gcongr <;> omega
    _ = (g + 2) ^ (2 * g + 5) := by ring

theorem aux_le_lem_22 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

theorem aux_le_lem_3302 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g : ℕ) : (g + 2) ^ (2 * g + 5) ≤ G (G g) := by
  have hc : (g + 2) ^ 2 ≤ G g :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have h1 : 2 * g + 5 ≤ G g + 2 := by nlinarith
  have h2 : g + 2 ≤ G g + 2 := by nlinarith
  calc (g + 2) ^ (2 * g + 5) ≤ (g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) h1
    _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_left h2 _
    _ ≤ G (G g) := hG.2 (G g)

theorem aux_sym_582 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (aux_le_lem_22 hG _)

theorem aux_le_lem_5574 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g : ℕ) : G (G g) ≤ G^[99] g := by
  have h : G^[99] g = G^[97] (G^[2] g) := Function.iterate_add_apply G 97 2 g
  rw [h]
  exact aux_sym_582 hG 97 _

end AuxNs2357

open AuxNs2357 in
theorem aux_lem_4891 : AuxNs2357 := by
  intro G G' hL Φ B _ _ s g h
  have hsub := aux_subset_lem_176 Φ B s g
  have hfin := (finsetDef_95 Φ B s g).finite_toSet.image auxDef_2187
  refine ⟨hfin.subset hsub, ?_⟩
  calc {κ : aux_sym_371 Φ B s | auxDef_3393 g κ}.ncard
      ≤ (auxDef_2187 '' (finsetDef_95 Φ B s g : Set (B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ))).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ (finsetDef_95 Φ B s g : Set (B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ)).ncard := Set.ncard_image_le (Finset.finite_toSet _)
    _ = (finsetDef_95 Φ B s g).card := Set.ncard_coe_finset _
    _ ≤ (g + 2) ^ (2 * g + 5) := card_le_lem_53 Φ B s g h
    _ ≤ G (G g) := aux_le_lem_3302 hL.1 g
    _ ≤ G^[99] g := aux_le_lem_5574 hL.1 g
    _ ≤ G' g := hL.2 g

end aux_sym_5167.V.aux_sym_7037.AuxNs207
