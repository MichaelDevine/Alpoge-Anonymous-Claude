module
public import Proofs.MvPolynomial.MvpolyAlgHomFinset12
public import Proofs.Derivation.DerivationMvpolyAlgHom5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open Module MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace AuxNs3328
variable {T : AuxNs3260 ρ} {t : ℕ} {E : AuxNs3328 T t}

namespace AuxNs260
variable (D : E.AuxNs260) {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (cardDef_61 r t + 1)) k}

def mvpolyAlgHomAevalDef_27 (c' : Fin (cardDef_61 r t + 1) → Fin (cardDef_61 r t + 1) → Fin (cardDef_61 r t + 1) →
      MvPolynomial (Fin (cardDef_61 r t + 1)) k) (a : Fin (cardDef_61 r t + 1)) (l : Fin (r + 1))
    (P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (κ : Fin t → k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (ξ aux_sym_444 : Fin (r + 1) → R) (U : Fin t → (DualNumber R)ˣ),
    ξ l = 1 → aux_sym_444 l = 0 → (∀ i, aeval (fun m => inl (ξ m) + inr (aux_sym_444 m) : Fin (r + 1) → DualNumber R) (ρ i) = 0) →
    ∑ m, aeval (fun m => (D.aux_sym_313 l (fun m => inl (ξ m) + inr (aux_sym_444 m)) U m).fst)
        (c' a ((index r t).symm (l, l, none)) m) * (D.aux_sym_313 l (fun m => inl (ξ m) + inr (aux_sym_444 m)) U m).snd =
      ∑ m, aeval ξ (P m) * aux_sym_444 m +
        ∑ j, algebraMap k R (κ j) * ((U j : DualNumber R).snd * (((U j)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst)

theorem ne_zero_of_option_aeval_lem (hT : ∀ j, T.AuxStruct170 j) (h_step_39170 : AuxNs70 ρ') (hC : D.AuxNs200 ρ') {L : Type} [Field L]
    [Algebra k L] {x : Fin (cardDef_61 r t + 1) → L} (hx : ∀ i, aeval x (ρ' i) = 0) {b₀ : Fin (r + 1)}
    (hb₀ : x (aux_sym_271 r t b₀ b₀ none) ≠ 0) {c : Fin (cardDef_61 r t + 1)} (hc : x c ≠ 0)
    (ε : Option (Fin t × Bool)) : x (aux_sym_271 r t (index r t c).2.1 (index r t c).2.1 ε) ≠ 0 := by
  obtain ⟨ξ, u, h1, h_step_22640, hxs⟩ := D.aux_lem_4483 h_step_39170 hC hx hb₀
  have key : ∀ m, x m ≠ 0 ↔ D.aux_sym_313 b₀ ξ u m ≠ 0 := fun m => by
    rw [← congrFun hxs m, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff, and_iff_right (inv_ne_zero hb₀)]
  have hc' : x (aux_sym_271 r t (index r t c).1 (index r t c).2.1 (index r t c).2.2) ≠ 0 := by
    rwa [show aux_sym_271 r t (index r t c).1 (index r t c).2.1 (index r t c).2.2 = c from
      (index r t).symm_apply_apply c]
  rw [key, D.iff_of_option_aeval_lem hT u h1 h_step_22640] at hc' ⊢
  exact ⟨hc'.2, hc'.2⟩

theorem alg_hom_aeval_of_mvpoly_lem_9 (hT : ∀ j, T.AuxStruct170 j) (h_step_39170 : AuxNs70 ρ') (hC : D.AuxNs200 ρ') {M : ℕ}
    {c' : Fin (cardDef_61 r t + 1) → Fin (cardDef_61 r t + 1) → Fin (cardDef_61 r t + 1) →
      MvPolynomial (Fin (cardDef_61 r t + 1)) k} (hhom : ∀ a b l, (c' a b l).IsHomogeneous M)
    (h_step_3470 : ∀ a b, ∑ l, c' a b l * X l = 0) {a : Fin (cardDef_61 r t + 1)} {l : Fin (r + 1)}
    {P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k} {κ : Fin t → k} (h_step_30040 : D.mvpolyAlgHomAevalDef_27 c' a l P κ) {L : Type}
    [Field L] [Algebra k L] {x y : Fin (cardDef_61 r t + 1) → L} (hxy : aux_sym_5167.AuxNs3151.AuxNs332 ρ' x y)
    (hl : x (aux_sym_271 r t l l none) ≠ 0) {b : Fin (r + 1)} {ε : Option (Fin t × Bool)} (hc : x (aux_sym_271 r t b l ε) ≠ 0) :
    auxDef_5937 M (c' a (aux_sym_271 r t l l none)) ∅ (aux_sym_271 r t l l none) x y =
      ∑ m, aeval (fun m => x (aux_sym_271 r t b m ε) / x (aux_sym_271 r t b l ε)) (P m) *
          ((x (aux_sym_271 r t b l ε) * y (aux_sym_271 r t b m ε) - x (aux_sym_271 r t b m ε) * y (aux_sym_271 r t b l ε)) /
            x (aux_sym_271 r t b l ε) ^ 2) +
        ∑ j, algebraMap k L (κ j) * (y (aux_sym_271 r t l l (some (j, true))) / x (aux_sym_271 r t l l (some (j, true))) -
          y (aux_sym_271 r t l l none) / x (aux_sym_271 r t l l none)) := by
  classical
  obtain ⟨-, h_step_26503⟩ := hxy
  let Z : Fin (cardDef_61 r t + 1) → DualNumber L := fun n => inl (x n) + inr (y n)
  have aux_sym_5944 : ∀ i, aeval Z (ρ' i) = 0 := fun i => by
    rw [AuxNs2311.aeval_of_mvpoly_lem_38, (h_step_26503 i).1, (h_step_26503 i).2]
    simp
  let s : DualNumber L := inl (x (aux_sym_271 r t l l none))⁻¹ + inr (-y (aux_sym_271 r t l l none) / x (aux_sym_271 r t l l none) ^ 2)
  let W : Fin (cardDef_61 r t + 1) → DualNumber L := s • Z
  have hW : ∀ m, W m = inl ((x (aux_sym_271 r t l l none))⁻¹ * x m) +
      inr ((y m * x (aux_sym_271 r t l l none) - x m * y (aux_sym_271 r t l l none)) / x (aux_sym_271 r t l l none) ^ 2) := fun m => by
    ext
    · simp [W, s, Z]
    · simp only [W, s, Z, Pi.smul_apply, smul_eq_mul, snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr,
        op_smul_eq_mul]
      field_simp
      ring
  have aux_sym_6200 : W (aux_sym_271 r t l l none) = 1 := by
    rw [hW]
    ext
    · simp [hl]
    · simp only [snd_add, snd_inl, snd_inr, zero_add, snd_one]
      ring
  have h_step_50687 : ∀ i, aeval W (ρ' i) = 0 := fun i => by
    obtain ⟨d, hd⟩ := h_step_39170 i
    rw [AuxNs2311.aeval_eq_of_mvpoly_lem_114 hd, aux_sym_5944, mul_zero]
  obtain ⟨Ξ, U, h_step_31708, h_step_41651, h_step_16388⟩ := hC (DualNumber L) l W aux_sym_6200 h_step_50687
  have h_step_53136 : Ξ = fun m => inl (Ξ m).fst + inr (Ξ m).snd := funext fun m => by ext <;> simp
  obtain ⟨Q, hQ⟩ := T.aux_sym_4273 (hT l) h_step_31708 h_step_41651
  have h_step_52881 : ∀ m, W (aux_sym_271 r t b m ε) = Ξ m * W (aux_sym_271 r t b l ε) := fun m => by
    rw [h_step_16388, aeval_eq_of_option_lem_4, aeval_eq_of_option_lem_4, h_step_31708, one_mul]
    ring
  have h_step_14214 : ∀ j, W (aux_sym_271 r t l l (some (j, true))) = (U j : DualNumber L) := fun j => by
    rw [h_step_16388, aeval_eq_of_option_lem_4, h_step_31708, D.fld_98 l _ Q Ξ hQ, one_mul, one_mul]
    rfl
  have key := h_step_30040 L (fun m => (Ξ m).fst) (fun m => (Ξ m).snd) U (by simp [h_step_31708]) (by simp [h_step_31708])
    (by rw [← h_step_53136]; exact h_step_41651)
  beta_reduce at key
  rw [← h_step_53136, ← h_step_16388] at key
  simp only [hW, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add] at key
  rw [← AuxNs2311.aeval_sum_eq_of_mvpoly_lem_4 (hhom a _) (h_step_3470 a _) hl]
  refine key.trans ?_
  have aux_sym_10045 : IsUnit s := (Units.mkOfMulEqOne s (Z (aux_sym_271 r t l l none)) (by simpa [W] using aux_sym_6200)).isUnit
  have h_step_24546 : ∀ m, Z (aux_sym_271 r t b m ε) = Ξ m * Z (aux_sym_271 r t b l ε) := fun m => aux_sym_10045.mul_left_cancel (by
    have h := h_step_52881 m
    simp only [W, Pi.smul_apply, smul_eq_mul] at h
    rw [h]
    ring)
  have hf : ∀ m, x (aux_sym_271 r t b m ε) = (Ξ m).fst * x (aux_sym_271 r t b l ε) := fun m => by
    simpa [Z] using congrArg TrivSqZeroExt.fst (h_step_24546 m)
  have hs : ∀ m, y (aux_sym_271 r t b m ε) = (Ξ m).fst * y (aux_sym_271 r t b l ε) + (Ξ m).snd * x (aux_sym_271 r t b l ε) := fun m => by
    have h := congrArg TrivSqZeroExt.snd (h_step_24546 m)
    simp only [Z, snd_mul, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add, smul_eq_mul,
      op_smul_eq_mul] at h
    rw [h]
  have hfst : ∀ m, (Ξ m).fst = x (aux_sym_271 r t b m ε) / x (aux_sym_271 r t b l ε) := fun m => by
    rw [eq_div_iff hc]
    linear_combination -(hf m)
  have hsnd : ∀ m, (Ξ m).snd = (x (aux_sym_271 r t b l ε) * y (aux_sym_271 r t b m ε) - x (aux_sym_271 r t b m ε) * y (aux_sym_271 r t b l ε)) / x (aux_sym_271 r t b l ε) ^ 2 := fun m => by
    rw [eq_div_iff (pow_ne_zero 2 hc)]
    linear_combination (-x (aux_sym_271 r t b l ε)) * hs m + y (aux_sym_271 r t b l ε) * hf m
  have hU : ∀ j, (U j : DualNumber L).snd * (((U j)⁻¹ : (DualNumber L)ˣ) : DualNumber L).fst =
      y (aux_sym_271 r t l l (some (j, true))) / x (aux_sym_271 r t l l (some (j, true))) - y (aux_sym_271 r t l l none) / x (aux_sym_271 r t l l none) := fun j => by
    have h1 := congrArg TrivSqZeroExt.fst (U j).inv_mul
    rw [fst_mul, ← h_step_14214 j, hW, fst_one] at h1
    simp only [fst_add, fst_inl, fst_inr, add_zero] at h1
    have hx : x (aux_sym_271 r t l l (some (j, true))) ≠ 0 := by
      rintro h
      rw [h, mul_zero, mul_zero] at h1
      exact zero_ne_one h1
    have hinv : (((U j)⁻¹ : (DualNumber L)ˣ) : DualNumber L).fst = x (aux_sym_271 r t l l none) / x (aux_sym_271 r t l l (some (j, true))) := by
      rw [eq_div_iff hx]
      apply mul_left_cancel₀ (inv_ne_zero hl)
      first | linear_combination h1 | linear_combination -h1 | (field_simp at h1 ⊢; linear_combination h1)
    rw [hinv, ← h_step_14214 j, hW]
    simp only [snd_add, snd_inl, snd_inr, zero_add]
    field_simp
  rw [show (fun m => (Ξ m).fst) = fun m => x (aux_sym_271 r t b m ε) / x (aux_sym_271 r t b l ε) from funext hfst]
  simp only [hsnd, hU]

end AuxNs260
end AuxNs3328
end AuxNs3019.AuxNs3294
