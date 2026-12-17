import Proofs.MvPolynomial.MvpolyMatrixDet184

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 AuxNs3991

namespace AuxNs2900

variable {s r : ℕ} {φ R : Type} [Fintype φ] [DecidableEq φ] [CommRing R]

omit [Fintype φ] in
theorem aux_le_lem_4144 (i i' : auxDef_14162 s r φ) (n : ℕ) : aux_sym_227 i n i' ≤ n := by
  unfold aux_sym_227; split_ifs <;> omega

theorem prod_eq_lem_85 (F : auxDef_14162 s r φ → R) (i : auxDef_14162 s r φ) (n : ℕ) :
    ∏ i', F i' ^ aux_sym_227 i n i' = F i ^ n := by
  simp only [aux_sym_227, pow_ite, pow_zero]
  rw [Finset.prod_ite_eq']
  simp

omit [DecidableEq φ] in
theorem prod_lem_6 (hfe : prodDef_80) (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → R) (x : aux_sym_758 s r φ → R) (E : R) (hE : aux_sym_636 c x (aux_decl_360 P 𝓛 g) * E = 1)
    (k : auxDef_14162 s r φ → ℕ) (hk : ∀ i, k i ≤ aux_sym_203 g) (a : Poly 𝓛.γ s r φ) :
    E * aux_sym_636 c x (aux_decl_9 P 𝓛 g k a) * ∏ i, aux_sym_636 c x (auxDef_3914 P 𝓛 i) ^ k i =
      aux_sym_636 c x a := by
  have hD : E * ∏ i, aux_sym_636 c x (auxDef_3914 P 𝓛 i) ^ aux_sym_203 g = 1 := by
    rw [mul_comm, ← hE, aux_decl_360, map_prod]
    simp only [map_pow]
  have h := hfe R (auxDef_14162 s r φ) (fun i => aux_sym_636 c x (auxDef_3914 P 𝓛 i)) (aux_sym_203 g) k E
    (aux_sym_636 c x a) hk hD
  rw [aux_decl_9, map_mul, map_prod]
  simp only [map_pow]
  exact h

omit [DecidableEq φ] in
theorem aux_lem_6867 (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → R) (x : aux_sym_758 s r φ → R) (E : R) (hE : aux_sym_636 c x (aux_decl_360 P 𝓛 g) * E = 1)
    (i : auxDef_14162 s r φ) : IsUnit (aux_sym_636 c x (auxDef_3914 P 𝓛 i)) := by
  have hu : IsUnit (aux_sym_636 c x (aux_decl_360 P 𝓛 g)) := ⟨⟨_, E, hE, by rw [mul_comm]; exact hE⟩, rfl⟩
  simp only [aux_decl_360, map_prod, map_pow] at hu
  exact (isUnit_pow_iff (by unfold aux_sym_203; positivity)).1
      (IsUnit.prod_iff.1 hu i (Finset.mem_univ i))

omit [Fintype φ] [DecidableEq φ] in
theorem aux_eq_lem_8430 (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r) (a : Bool) :
    auxDef_3914 P 𝓛 (auxDef_10874 a) = aux_sym_4795 a := rfl

omit [Fintype φ] [DecidableEq φ] in
theorem aux_eq_lem_9050 (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r) (l : Fin s ⊕ Fin r) :
    auxDef_3914 P 𝓛 (auxDef_620 l) = aux_sym_271 l := rfl

end AuxNs2900

open AuxNs2900 in
theorem aux_lem_26114 : AuxNs2900 := by
  intro hfe s r D W T θ e t g φ _ _ P 𝓛 hP R _ c x E hE
  have hW : W ≤ g := by have := hP.2.2; omega
  have hN : g + 1 ≤ aux_sym_203 g := by
    have : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow two_ne_zero _
    unfold aux_sym_203; omega
  have key := prod_lem_6 hfe P 𝓛 g c x E hE
  refine ⟨by simp [auxDef_7563, size], fun f => ⟨fun l => ?_, ?_⟩⟩
  · have hl := (hP.1.2.2.2.1 f).1 l
    have aux_sym_5336 := key (aux_sym_227 (auxDef_10874 (P.shape f).real) ((P.shape f).e l).toNat)
      (fun i => (aux_le_lem_4144 _ i _).trans (by omega)) (auxDef_7043 P 𝓛 f l)
    have aux_sym_5555 := key (aux_sym_227 (auxDef_620 l) 1 + aux_sym_227 (auxDef_10874 (P.shape f).real)
        (-(P.shape f).e l).toNat)
      (fun i => (Nat.add_le_add (aux_le_lem_4144 _ i _) (aux_le_lem_4144 _ i _)).trans (by omega))
      (auxDef_10921 P 𝓛 f l)
    have e1 : aux_sym_636 c x (auxDef_7043 P 𝓛 f l) = aux_sym_636 c x (aux_sym_271 l) *
        aux_sym_636 c x (aux_sym_4795 (P.shape f).real) ^ (-(P.shape f).e l).toNat := by
      simp only [auxDef_7043, map_mul, map_pow]
    have e2 : aux_sym_636 c x (auxDef_10921 P 𝓛 f l) =
        aux_sym_636 c x (aux_sym_4795 (P.shape f).real) ^ (if (P.shape f).kind = 2 then 1 else 0) *
          aux_sym_636 c x (aux_sym_4795 (P.shape f).real) ^ ((P.shape f).e l).toNat := by
      rw [auxDef_10921, pow_add, map_mul, map_pow, map_pow]
    rw [e1] at aux_sym_5336
    rw [e2] at aux_sym_5555
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_eq_lem_85, aux_eq_lem_8430,
      aux_eq_lem_9050, pow_one] at aux_sym_5336 aux_sym_5555
    have hu := (aux_lem_6867 P 𝓛 g c x E hE (auxDef_10874 (P.shape f).real)).pow
      ((P.shape f).e l).toNat
    rw [aux_eq_lem_8430] at hu
    have aux_sym_538 : aux_sym_636 c x (auxDef_11667 P 𝓛 g 0 f (.inl (.inl (.inl (some l))))) =
      aux_sym_636 c x (aux_decl_9 P 𝓛 g (aux_sym_227 (auxDef_10874 (P.shape f).real) ((P.shape f).e l).toNat)
        (auxDef_7043 P 𝓛 f l)) := rfl
    have aux_sym_4369 : aux_sym_636 c x (auxDef_11667 P 𝓛 g 0 f (.inl (.inl (.inr l)))) =
      aux_sym_636 c x (aux_decl_9 P 𝓛 g (aux_sym_227 (auxDef_620 l) 1 +
        aux_sym_227 (auxDef_10874 (P.shape f).real) (-(P.shape f).e l).toNat) (auxDef_10921 P 𝓛 f l)) := rfl
    dsimp only [auxDef_7563]
    rw [aux_sym_538, aux_sym_4369]
    refine ⟨by rw [← aux_sym_5336]; ring, hu.mul_right_cancel ?_⟩
    rw [mul_assoc, aux_sym_5336, aux_sym_5555]
  · have aux_sym_3657 := key 0 (fun i => Nat.zero_le _) (auxDef_3256 P 𝓛 e t f)
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at aux_sym_3657
    have aux_sym_8738 : aux_sym_636 c x (optionDef_74 P 𝓛 D W T e t g none f) =
      aux_sym_636 c x (aux_decl_9 P 𝓛 g 0 (auxDef_3256 P 𝓛 e t f)) := rfl
    dsimp only [auxDef_7563]
    rw [aux_sym_8738, aux_sym_3657, auxDef_3256, map_pow]
