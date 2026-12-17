module

public import Proofs.Derivation.DerivationPolyAlgHom2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
namespace PolyFinsetNs3

open Polynomial DerivationPolyNs2 Finset

variable {L α : Type} [Field L] [DecidableEq α] (s : Finset α) (a w : α → L)

def polyProdDef_3 : L[X] := ∏ p ∈ s, (X - C (a p))

def polyProdDef_7 (p : α) : L[X] := ∏ q ∈ s.erase p, (X - C (a q))

def aux_sym_276 : L[X] := ∑ p ∈ s, C (w p) * polyProdDef_7 s a p

def auxDef_249 (j : ℕ) : L := ∑ p ∈ s, w p * a p ^ j

omit [DecidableEq α] in
theorem poly_card_eq_lem_2 : (polyProdDef_3 s a).natDegree = s.card := by
  rw [polyProdDef_3, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

omit [DecidableEq α] in
theorem poly_lem_55 : (polyProdDef_3 s a).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem aux_eq_lem_2337 {p : α} (hp : p ∈ s) : (X - C (a p)) * polyProdDef_7 s a p = polyProdDef_3 s a :=
  mul_prod_erase s (fun q => X - C (a q)) hp

theorem card_lem_128 {p : α} (hp : p ∈ s) (c : L) : AuxNs1035 (C c * polyProdDef_7 s a p) 1 s.card := by
  right
  have h1 : (polyProdDef_7 s a p).natDegree = s.card - 1 := by
    rw [polyProdDef_7, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    simp [card_erase_of_mem hp]
  have h2 := natDegree_C_mul_le c (polyProdDef_7 s a p)
  have h3 := card_pos.2 ⟨p, hp⟩
  omega

theorem aux_sym_1888 : AuxNs1035 (aux_sym_276 s a w) 1 s.card :=
  AuxNs1035.aux_sym_39 _ _ fun _ hp => card_lem_128 s a hp _

theorem sum_mem_lem_40 (J : ℕ) : X ^ J * aux_sym_276 s a w =
    polyProdDef_3 s a * ∑ i ∈ range J, C (auxDef_249 s a w (J - 1 - i)) * X ^ i +
      aux_sym_276 s a (fun p => w p * a p ^ J) := by
  have hg : ∀ p ∈ s, X ^ J * (C (w p) * polyProdDef_7 s a p) = polyProdDef_3 s a *
      (C (w p) * ∑ i ∈ range J, X ^ i * C (a p) ^ (J - 1 - i)) + C (w p * a p ^ J) * polyProdDef_7 s a p := by
    intro p hp
    have e := Commute.geom_sum₂_mul (Commute.all (X : L[X]) (C (a p))) J
    rw [← aux_eq_lem_2337 s a hp, map_mul, map_pow]
    linear_combination (-(C (w p) * polyProdDef_7 s a p)) * e
  have hsum : ∑ p ∈ s, C (w p) * ∑ i ∈ range J, X ^ i * C (a p) ^ (J - 1 - i) =
      ∑ i ∈ range J, C (auxDef_249 s a w (J - 1 - i)) * X ^ i := by
    simp only [auxDef_249, mul_sum, map_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => ?_
    rw [map_mul, map_pow]
    ring
  rw [aux_sym_276, mul_sum, sum_congr rfl hg, sum_add_distrib, ← mul_sum, hsum, aux_sym_276]

theorem of_poly_lem_116 {F : L[X]} {J d n : ℕ} (h : AuxNs1035 F (J + d) n) : AuxNs1035 (X ^ J * F) d n := by
  rcases h with rfl | h
  · simp [aux_lem_3742]
  · right
    have := natDegree_mul_le (p := (X : L[X]) ^ J) (q := F)
    rw [natDegree_X_pow] at this
    omega

theorem card_lem_122 (d : ℕ) (h : ∀ j, j + 1 < d → auxDef_249 s a w j = 0) :
    AuxNs1035 (aux_sym_276 s a w) d s.card := by
  rcases Nat.lt_or_ge d 2 with hd | hd
  · exact (aux_sym_1888 s a w).mono (by omega) le_rfl
  have e := sum_mem_lem_40 s a w (d - 1)
  rw [sum_eq_zero fun i hi => by rw [h _ (by simp at hi; omega), map_zero, zero_mul], mul_zero, zero_add] at e
  rcases eq_or_ne (aux_sym_276 s a w) 0 with h0 | h0
  · exact Or.inl h0
  right
  rcases aux_sym_1888 s a (fun p => w p * a p ^ (d - 1)) with h1 | h1
  · exact absurd (e.trans h1) (mul_ne_zero (pow_ne_zero _ X_ne_zero) h0)
  · rw [← e, natDegree_mul (pow_ne_zero _ X_ne_zero) h0, natDegree_X_pow] at h1
    omega

theorem eq_zero_of_card_lem_4 (d : ℕ) (hF : AuxNs1035 (aux_sym_276 s a w) d s.card) (j : ℕ) (hj : j + 1 < d) :
    auxDef_249 s a w j = 0 := by
  set J := d - 1
  set G : L[X] := ∑ i ∈ range J, C (auxDef_249 s a w (J - 1 - i)) * X ^ i
  have e := sum_mem_lem_40 s a w J
  have h_step_34073 : AuxNs1035 (polyProdDef_3 s a * G) 1 s.card := by
    rw [eq_sub_of_add_eq e.symm]
    exact (of_poly_lem_116 (hF.mono (by omega) le_rfl)).aux_sym_60 (aux_sym_1888 s a _)
  have hG : G = 0 := by
    by_contra hG
    rcases h_step_34073 with h | h
    · exact mul_ne_zero (poly_lem_55 s a).ne_zero hG h
    · rw [natDegree_mul (poly_lem_55 s a).ne_zero hG, poly_card_eq_lem_2] at h
      omega
  have hc := congrArg (fun q => coeff q (J - 1 - j)) hG
  simp only [G, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [sum_eq_single (J - 1 - j) (fun b _ hb => if_neg (Ne.symm hb)) (fun hn => by simp at hn; omega),
    if_pos rfl] at hc
  rwa [show J - 1 - (J - 1 - j) = j by omega] at hc

end PolyFinsetNs3
end AuxNs3019.AuxNs6255
