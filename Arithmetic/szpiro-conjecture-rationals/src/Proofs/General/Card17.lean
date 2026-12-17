module
public import Proofs.WittVector.WittNumberFieldPlace

@[expose] public section

namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_5167.V.aux_sym_286
open Fintype (card)

private def auxDef_1189 {Φ B : Type} {s : ℕ} (g : ℕ)
    (x : B × Φ × Bool × (Fin s → Fin (2 * g + 1)) × Fin (g + 1) × Fin (g + 1)) : aux_sym_371 Φ B s :=
  ⟨x.1, x.2.1, x.2.2.1, fun i => (x.2.2.2.1 i : ℤ) - g, x.2.2.2.2.1, x.2.2.2.2.2⟩

private theorem aux_subset_lem_111 {Φ B : Type} {s : ℕ} (g : ℕ) :
    {κ : aux_sym_371 Φ B s | auxDef_3393 g κ} ⊆ Set.range (auxDef_1189 g) := by
  rintro ⟨b, f, o, e, ε, N⟩ ⟨he, hN⟩
  dsimp only at he hN
  refine ⟨(b, f, o, fun i => ⟨(e i + g).toNat, ?_⟩, ⟨ε, by omega⟩, ⟨N, by omega⟩), ?_⟩
  · have := he i
    omega
  · simp only [auxDef_1189, aux_sym_371.mk.injEq, true_and, and_true]
    funext i
    have := he i
    omega

private theorem card_le_lem_411 (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ)
    (h : s + card Φ + card B ≤ g) :
    card B * (card Φ * (2 * ((2 * g + 1) ^ s * ((g + 1) * (g + 1))))) ≤ (2 * g + 2) ^ (g + 5) := by
  have hB : card B ≤ 2 * g + 2 := by omega
  have hΦ : card Φ ≤ 2 * g + 2 := by omega
  have hg : g + 1 ≤ 2 * g + 2 := by omega
  have hs : (2 * g + 1) ^ s ≤ (2 * g + 2) ^ g :=
    (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) (by omega))
  calc card B * (card Φ * (2 * ((2 * g + 1) ^ s * ((g + 1) * (g + 1)))))
      ≤ (2 * g + 2) * ((2 * g + 2) * ((2 * g + 2) * ((2 * g + 2) ^ g *
          ((2 * g + 2) * (2 * g + 2))))) :=
        Nat.mul_le_mul hB (Nat.mul_le_mul hΦ (Nat.mul_le_mul (by omega)
          (Nat.mul_le_mul hs (Nat.mul_le_mul hg hg))))
    _ = (2 * g + 2) ^ (g + 5) := by ring

private theorem aux_le_lem_6789 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g : ℕ) :
    (2 * g + 2) ^ (g + 5) ≤ G (G g) := by
  have h1 : 4 * g + 4 ≤ G g :=
    calc 4 * g + 4 ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
  calc (2 * g + 2) ^ (g + 5) ≤ (G g + 2) ^ (g + 5) := by gcongr; omega
    _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G g) := hG.2 _

theorem aux_lem_4891 : AuxNs2357 := by
  intro G G' hL Φ B _ _ s g h
  have hsub := aux_subset_lem_111 (Φ := Φ) (B := B) (s := s) g
  have hfin : (Set.range (auxDef_1189 (Φ := Φ) (B := B) (s := s) g)).Finite := Set.finite_range _
  refine ⟨hfin.subset hsub, ?_⟩
  have aux_sym_8526 : id ≤ G := fun b => show b ≤ G b from
    ((by omega : b ≤ b + 2).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hL.1.2 b)
  calc {κ : aux_sym_371 Φ B s | auxDef_3393 g κ}.ncard
      ≤ (Set.range (auxDef_1189 (Φ := Φ) (B := B) (s := s) g)).ncard :=
        Set.ncard_le_ncard hsub hfin
    _ ≤ card B * (card Φ * (2 * ((2 * g + 1) ^ s * ((g + 1) * (g + 1))))) := by
        rw [← Set.image_univ]
        refine (Set.ncard_image_le Set.finite_univ).trans ?_
        simp [Set.ncard_univ, Nat.card_eq_fintype_card]
    _ ≤ (2 * g + 2) ^ (g + 5) := card_le_lem_411 Φ B s g h
    _ ≤ G (G g) := aux_le_lem_6789 hL.1 g
    _ ≤ G^[99] g := Function.monotone_iterate_of_id_le aux_sym_8526 (by norm_num : 2 ≤ 99) g
    _ ≤ G' g := hL.2 g

end aux_sym_5167.V.aux_sym_7037.AuxNs207
