import Proofs.Ideal.IdealLocalRingFinsetEqZero

noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs4238
open AuxNs6291 AuxNs3716
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (L : AuxNs2638)
include L

theorem aux_lem_27824 {P : aux_sym_9762 k K} {a b : ℤ} {f : K} (h : P.aux_decl_218 a f) (hb : b ≤ a) : P.aux_decl_218 b f :=
  h.imp id (le_trans hb)

theorem aux_lem_26278 {P : aux_sym_9762 k K} {a : ℤ} {f g : K} (h1 : P.aux_decl_218 a f) (h2 : P.aux_decl_218 a g) :
    P.aux_decl_218 a (f + g) := L.aux_sym_3120 k K P a f g h1 h2

theorem aux_sym_1014 {P : aux_sym_9762 k K} {a b : ℤ} {f g : K} (h1 : P.aux_decl_218 a f) (h2 : P.aux_decl_218 b g) :
    P.aux_decl_218 (a + b) (f * g) := by
  by_cases hf : f = 0
  · left; simp [hf]
  by_cases hg : g = 0
  · left; simp [hg]
  rcases h1 with h1 | h1
  · exact absurd h1 hf
  rcases h2 with h2 | h2
  · exact absurd h2 hg
  right; rw [L.aux_sym_7194 k K P f g hf hg]; omega

theorem aux_sym_1816 (P : aux_sym_9762 k K) (c : k) : P.aux_decl_218 0 (algebraMap k K c) := by
  by_cases hc : c = 0
  · left; simp [hc]
  · right; rw [L.fld_124 k K P c hc]

theorem aux_lem_12882 (P : aux_sym_9762 k K) (m : ℕ) : P.aux_decl_218 0 (m : K) := by
  rw [← map_natCast (algebraMap k K) m]; exact aux_sym_1816 L P _

theorem aux_sym_7075 {P : aux_sym_9762 k K} {a : ℤ} {f : K} (h : P.aux_decl_218 a f) : P.aux_decl_218 a (-f) := by
  have h1 : P.aux_decl_218 0 (algebraMap k K (-1)) := aux_sym_1816 L P (-1)
  have := aux_sym_1014 L h1 h
  rw [map_neg, map_one, neg_one_mul, zero_add] at this
  exact this

theorem aux_sym_3675 {P : aux_sym_9762 k K} {a : ℤ} {f g : K} (h1 : P.aux_decl_218 a f) (h2 : P.aux_decl_218 a g) :
    P.aux_decl_218 a (f - g) := by
  rw [sub_eq_add_neg]; exact aux_lem_26278 L h1 (aux_sym_7075 L h2)

theorem aux_eq_lem_10546 {P : aux_sym_9762 k K} {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.aux_sym_61 (f / g) = P.aux_sym_61 f - P.aux_sym_61 g := by
  rw [div_eq_mul_inv, L.aux_sym_7194 k K P f g⁻¹ hf (inv_ne_zero hg), aux_eq_lem_15486 L hg]; ring

theorem aux_lem_108 {P : aux_sym_9762 k K} {f : K} (hf : f ≠ 0) (m : ℕ) : P.aux_sym_61 (f ^ m) = m * P.aux_sym_61 f := by
  induction m with
  | zero =>
    have := L.fld_124 k K P 1 one_ne_zero
    rw [map_one] at this; simp [this]
  | succ m ih =>
    rw [pow_succ, L.aux_sym_7194 k K P _ _ (pow_ne_zero _ hf) hf, ih]; push_cast; ring

theorem aux_iff_lem_627 {P : aux_sym_9762 k K} {a : ℤ} {f : K} (hf : f ≠ 0) : P.aux_decl_218 a f ↔ a ≤ P.aux_sym_61 f := by
  constructor
  · rintro (h | h)
    · exact absurd h hf
    · exact h
  · exact Or.inr

theorem aux_ne_zero_lem_585 {P : aux_sym_9762 k K} {z : K} (hz : P.aux_sym_61 z = 1) : z ≠ 0 := by
  rintro rfl; rw [aux_sym_210] at hz; exact absurd hz (by norm_num)

theorem alg_hom_ne_lem_9 {P : aux_sym_9762 k K} {z : K} (hz : P.aux_sym_61 z = 1) :
    ∀ c : k, z ≠ algebraMap k K c := by
  rintro c rfl
  by_cases hc : c = 0
  · rw [hc, map_zero, aux_sym_210] at hz; exact absurd hz (by norm_num)
  · rw [L.fld_124 k K P c hc] at hz; exact absurd hz (by norm_num)

theorem aux_lem_3550 {P : aux_sym_9762 k K} {z : K} (hz : P.aux_sym_61 z = 1) (D : Derivation k K K) (hD : D z = 1)
    {f : K} (hf : P.aux_decl_218 0 f) : P.aux_decl_218 0 (D f) := by
  let a : Derivation ℤ K K := D.restrictScalars ℤ
  have hc : ∀ c : k, a (algebraMap k K c) = algebraMap k K ((0 : Derivation ℤ k k) c) := by
    intro c; simp [a]
  have h := (L.fld_264 k K P z a 0 hz hc).1
  have aux_sym_10234 : a z ∈ P.R := by
    show D z ∈ P.R
    rw [hD]; exact P.R.one_mem
  have := h.mpr aux_sym_10234 f ((L.aux_sym_1768 k K P f).mpr hf)
  exact (L.aux_sym_1768 k K P _).mp this

theorem of_derivation_lem_39 {P : aux_sym_9762 k K} {z : K} (hz : P.aux_sym_61 z = 1) (D : Derivation k K K) (hD : D z = 1)
    {f : K} (hf : f ≠ 0) : P.aux_decl_218 (P.aux_sym_61 f - 1) (D f) := by
  have h_step_18726 := aux_ne_zero_lem_585 L hz
  rcases le_or_gt 0 (P.aux_sym_61 f) with hn | hn
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, P.aux_sym_61 f = m := ⟨(P.aux_sym_61 f).toNat, by omega⟩
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      exact aux_lem_27824 L (aux_lem_3550 L hz D hD (Or.inr (by omega))) (by omega)
    have hu : P.aux_decl_218 0 (f / z ^ m) := by
      right; rw [aux_eq_lem_10546 L hf (pow_ne_zero _ h_step_18726), aux_lem_108 L h_step_18726, hz, hm]; simp
    have hfu : f = f / z ^ m * z ^ m := by field_simp
    have hDf : D f = f / z ^ m * (m * z ^ (m - 1)) + z ^ m * D (f / z ^ m) := by
      conv_lhs => rw [hfu]
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, hD, mul_one]
    rw [hDf]
    apply aux_lem_26278 L
    · have h1 := aux_sym_1014 L hu (aux_sym_1014 L (aux_lem_12882 L P m) (Or.inr (by
        rw [aux_lem_108 L h_step_18726, hz, mul_one]) : P.aux_decl_218 ((m - 1 : ℕ) : ℤ) (z ^ (m - 1))))
      exact aux_lem_27824 L h1 (by omega)
    · have h2 := aux_sym_1014 L (Or.inr (by rw [aux_lem_108 L h_step_18726, hz, mul_one]) : P.aux_decl_218 (m : ℤ) (z ^ m))
        (aux_lem_3550 L hz D hD hu)
      exact aux_lem_27824 L h2 (by omega)
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, P.aux_sym_61 f = -m := ⟨(-P.aux_sym_61 f).toNat, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hu : P.aux_decl_218 0 (f * z ^ m) := by
      right; rw [L.aux_sym_7194 k K P _ _ hf (pow_ne_zero _ h_step_18726), aux_lem_108 L h_step_18726, hz, hm]; simp
    have hlb := D.leibniz f (z ^ m)
    rw [Derivation.leibniz_pow] at hlb
    simp only [smul_eq_mul, nsmul_eq_mul, hD, mul_one] at hlb
    have h_step_11302 : z ^ m * D f = D (f * z ^ m) - f * (m * z ^ (m - 1)) := by rw [hlb]; ring
    have h1 : P.aux_decl_218 (-1) (z ^ m * D f) := by
      rw [h_step_11302]
      apply aux_sym_3675 L (aux_lem_27824 L (aux_lem_3550 L hz D hD hu) (by norm_num))
      have := aux_sym_1014 L (Or.inr (le_of_eq hm.symm) : P.aux_decl_218 (-(m : ℤ)) f)
        (aux_sym_1014 L (aux_lem_12882 L P m) (Or.inr (by
        rw [aux_lem_108 L h_step_18726, hz, mul_one]) : P.aux_decl_218 ((m - 1 : ℕ) : ℤ) (z ^ (m - 1))))
      exact aux_lem_27824 L this (by omega)
    have h2 : P.aux_decl_218 (-(m : ℤ)) (z ^ m)⁻¹ := by
      right; rw [aux_eq_lem_15486 L (pow_ne_zero _ h_step_18726), aux_lem_108 L h_step_18726, hz]; simp
    have := aux_sym_1014 L h1 h2
    rw [mul_comm (z ^ m) (D f), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h_step_18726), mul_one] at this
    exact aux_lem_27824 L this (by omega)

end aux_sym_5167.aux_sym_7037.AuxNs4238
