import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation3

set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_6397
open Matrix aux_sym_9078.aux_sym_6091
variable {g : ℕ} {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
  {ζ : ℤ → F} {u : AuxStruct24 g → F}

lemma aux_sym_10783 {R : Type} [CommRing R] {l : ℤ} {ζ : ℤ → R} {u : AuxStruct24 g → R} (S : aux_sym_10109 (2 * l) ζ u) (C : AuxNs196 g ℤ) (a : AuxStruct24 g) :
    u ((1 + (32 * l) • C) *ᵥ a) = ζ (32 * l * aux_sym_251 (C *ᵥ a) a) * u a := by
  have : (1 + (32 * l) • C) *ᵥ a = a + (4 * (2 * l)) • ((4 : ℤ) • C *ᵥ a) := by
    rw [add_mulVec, one_mulVec, smul_mulVec]; module
  rw [this, aux_eq_lem_15237 S, aux_eq_lem_6916]; congr 2; ring

lemma aux_lem_3642 (L : ℕ) (hL : Odd L) (S : aux_sym_10109 (2 * L) ζ u) (H : aux_sym_1148 (2 * L) u) (h2 : v 2 = 1) (hl : v (L : F) = 1)
    (hP : AuxNs369 L ζ) (G : aux_sym_8606 v L u) {A : AuxNs196 g ℤ} (hA : aux_sym_5904 32 A) {κ : F} (hκ : v κ ≤ 1)
    (e : ∀ a, v (κ * u (A *ᵥ a) - u a) < 1) : v (κ - 1) < 1 ∧ ∀ a, u (A *ᵥ a) = u a := by
  have h_step_43083 : (L : ℤ) ≠ 0 := by obtain ⟨k, hk⟩ := hL; omega
  wlog h1 : AuxNs1940 32 A 1 generalizing A
  · have c := aux_lem_10607 (hA.resolve_left h1)
    simpa only [neg_mulVec, S.even] using this (.inl c) (by simpa only [neg_mulVec, S.even] using e) c
  have one : AuxNs1940 32 (1 : AuxNs196 g ℤ) 1 := fun i j => by simp
  have c := aux_lem_23070 hL one h1 (aux_lem_26172 v L hL S H h2 hl hP G one h1 hκ fun a => by
    rw [one_mulVec, Valuation.map_sub_swap]; exact e a)
  obtain ⟨C, hC⟩ := aux_sym_4059.1 c
  have eA : A = 1 + (32 * L : ℤ) • (-C) := by rw [smul_neg, hC]; push_cast; simp
  have k : ∀ a, v (κ * ζ (32 * L * aux_sym_251 (-C *ᵥ a) a) - 1) < 1 := fun a => by
    obtain ⟨m, hm⟩ := (aux_lem_3782 v S H h_step_43083 h2 G a).2
    have := e (a + (2 * L : ℤ) • m)
    rw [eA, aux_sym_10783 S, ← mul_assoc, ← sub_one_mul, map_mul, hm, mul_one,
      aux_eq_lem_14873 S (b := 32 * L * aux_sym_251 (-C *ᵥ a) a)
        (2 * (aux_sym_251 (-C *ᵥ a) m + aux_sym_251 (-C *ᵥ m) a + 2 * L * aux_sym_251 (-C *ᵥ m) m)) (by
          simp only [mulVec_add, mulVec_smul, aux_eq_lem_9358, aux_eq_lem_2747, aux_eq_lem_6916, aux_eq_lem_12349]; ring)] at this
    exact this
  have aux_sym_5270 : v (κ - 1) < 1 := by simpa [S.z0] using k 0
  refine ⟨aux_sym_5270, fun a => ?_⟩
  rw [eA, aux_sym_10783 S, aux_eq_lem_4209 v (ω := ζ _) hl ?_ ?_, one_mul]
  · rw [← aux_eq_lem_6015 S, ← aux_eq_lem_8996 S (aux_sym_251 (-C *ᵥ a) a)]; congr 1; ring
  · have : ∀ ω : F, ω - 1 = κ * ω - 1 - (κ - 1) * ω := fun ω => by ring
    rw [this]
    exact v.map_sub_lt (k a) (by rwa [map_mul, aux_eq_lem_8904 v S (by omega), mul_one])

end aux_sym_9078.aux_sym_6397
