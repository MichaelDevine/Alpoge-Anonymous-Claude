import Proofs.MvPolynomial.MvpolyDetCard

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 AuxNs3991

namespace AuxNs4830

variable {s r : ℕ} {φ : Type}

theorem prod_eq_lem_85 [Fintype φ] [DecidableEq φ] {R : Type} [CommMonoid R]
    (F : auxDef_14162 s r φ → R) (i₀ : auxDef_14162 s r φ) (n : ℕ) :
    ∏ i, F i ^ AuxNs3991.aux_sym_227 i₀ n i = F i₀ ^ n := by
  simp [AuxNs3991.aux_sym_227, pow_ite]

theorem aux_sym_9974 {ι : Type} [Fintype ι] (κ : AuxNs38 ι) (D W : ℕ) :
    κ.aux_sym_308 D W ≤ D + W + 2 * ∑ l, (κ.e l).natAbs + 1 := by
  unfold AuxNs38.aux_sym_308
  generalize κ.kind = k
  fin_cases k <;> simp
  omega

theorem sum_lem_238 {κ : AuxNs38 (Fin s ⊕ Fin r)} {W : ℕ} (h : κ.auxDef_3529 W) :
    ∑ l, (κ.e l).natAbs ≤ (s + r) * W := by
  calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => h.1 l
    _ = (s + r) * W := by simp

theorem aux_le_lem_6468 [Fintype φ] [DecidableEq φ] {P : aux_sym_3711 s r φ} {D W T θ g : ℕ}
    (hP : P.AuxNs4519 W T θ g) (hg : s + r + D + W ≤ g) (j : Fin (s + 1)) (f : φ)
    (i : auxDef_14162 s r φ) : auxDef_1022 P D W j f i ≤ aux_sym_203 g := by
  obtain ⟨-, -, -, h_step_3829, hG, -⟩ := hP
  have h1 := aux_sym_9974 (P.shape f) D W
  have h2 := sum_lem_238 (h_step_3829 f)
  have h3 := (hG (j : ℕ)).1
  have h4 : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have hs : ∀ (i₀ : auxDef_14162 s r φ) n, AuxNs3991.aux_sym_227 i₀ n i ≤ n := fun i₀ n => by
    unfold AuxNs3991.aux_sym_227
    split_ifs <;> omega
  have hk : auxDef_1022 P D W j f i ≤ (P.shape f).aux_sym_308 D W + P.G j := by
    have h5 := hs (auxDef_10874 (P.shape f).real) ((P.shape f).aux_sym_308 D W)
    have aux_sym_10106 := hs auxDef_12527 (P.G j)
    simp only [auxDef_1022, Pi.add_apply]
    split_ifs
    · omega
    · simp only [Pi.zero_apply]
      omega
  unfold aux_sym_203
  nlinarith

theorem prod_lem_96 [Fintype φ] [DecidableEq φ] (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r)
    (D W : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : aux_sym_758 s r φ → R) (j : Fin (s + 1))
    (f : φ) : ∏ i, aux_sym_636 c x (auxDef_3914 P 𝓛 i) ^ auxDef_1022 P D W j f i =
      aux_sym_636 c x (aux_sym_4795 (P.shape f).real) ^ (P.shape f).aux_sym_308 D W *
        aux_sym_636 c x (size (P.shape f).real) ^ P.G j := by
  simp only [auxDef_1022, Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_eq_lem_85]
  cases (P.shape f).real
  · simp [auxDef_3914, auxDef_10874, size]
  · simp only [↓reduceIte, prod_eq_lem_85]
    simp [auxDef_3914, auxDef_10874, auxDef_12527, size]

end AuxNs4830

open AuxNs4830 in
theorem aux_lem_20694 : AuxNs4830 := by
  intro hFE s r D W T θ e t g φ _ _ P 𝓛 h_step_10179 R _ c x E hE z f j κ u v
  obtain ⟨hP, -, hg⟩ := h_step_10179
  have hden : E * ∏ i, aux_sym_636 c x (auxDef_3914 P 𝓛 i) ^ aux_sym_203 g = 1 := by
    rw [mul_comm, ← hE]
    simp [aux_decl_360, map_prod, map_pow]
  have key := hFE R (auxDef_14162 s r φ) (fun i => aux_sym_636 c x (auxDef_3914 P 𝓛 i)) (aux_sym_203 g)
    (auxDef_1022 P D W j f) E (aux_sym_636 c x (prodDef_51 P 𝓛 D T j f))
    (fun i => aux_le_lem_6468 hP (by omega) j f i) hden
  rw [prod_lem_96] at key
  calc z.β (some j) f * u ^ κ.aux_sym_308 D W * v ^ P.G j
      = E * (aux_sym_636 c x (prodDef_51 P 𝓛 D T j f) * ∏ i, aux_sym_636 c x (auxDef_3914 P 𝓛 i) ^
          (aux_sym_203 g - auxDef_1022 P D W j f i)) * (aux_sym_636 c x (aux_sym_4795 (P.shape f).real) ^
          (P.shape f).aux_sym_308 D W * aux_sym_636 c x (size (P.shape f).real) ^ P.G j) := by
        simp only [z, κ, u, v, auxDef_7563, optionDef_74, aux_decl_9, Option.elim, map_mul,
          map_prod, map_pow]
        ring
    _ = aux_sym_636 c x (prodDef_51 P 𝓛 D T j f) := key
    _ = _ := by simp [z, auxDef_7563, prodDef_51, map_prod, map_pow]

end aux_sym_5167.AuxNs1036
