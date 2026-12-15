import Proofs.SchemesCurves.TorsionPointsDiffDerivNorm

set_option autoImplicit false
noncomputable section
open AbelianSetting CategoryTheory MonObj Matrix Multiplicative MulAction

namespace TorsionPoints.P.CombinatoricsGraphNs588

section
variable {MatrixLinearNs1222 β : Type} [Group MatrixLinearNs1222] [Fintype β] [DecidableEq β]

def ev (n : ℕ+) : TorsionPoints.CoreArithmeticNs2548 →+* ZMod n := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp TorsionPoints.CoreArithmeticNs2548.subtype

theorem matrix_eq_lem_658 {κ : Type} (n : ℕ+) (u : Matrix κ β TorsionPoints.CoreArithmeticNs2548) : TorsionPoints.matrix_linear_exists_lem_470 n u = u.map (ev n) := rfl

def matrix_linear_eq_lem_120 (L : TorsionPoints.WittSubspaceNs1120 MatrixLinearNs1222 β) (n : ℕ+) : MulAction MatrixLinearNs1222 (β → ZMod n) where
  smul s p := TorsionPoints.matrix_linear_exists_lem_470 n (L.ρ s) *ᵥ p
  one_smul p := by
    change TorsionPoints.matrix_linear_exists_lem_470 n (L.ρ 1) *ᵥ p = p
    rw [map_one, matrix_eq_lem_658, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  mul_smul s t p := by
    change TorsionPoints.matrix_linear_exists_lem_470 n (L.ρ (s * t)) *ᵥ p = TorsionPoints.matrix_linear_exists_lem_470 n (L.ρ s) *ᵥ (TorsionPoints.matrix_linear_exists_lem_470 n (L.ρ t) *ᵥ p)
    rw [map_mul, matrix_eq_lem_658, matrix_eq_lem_658, matrix_eq_lem_658, Matrix.map_mul, mulVec_mulVec]

def pm (L : TorsionPoints.WittSubspaceNs1120 MatrixLinearNs1222 β) (n : ℕ+) : MatrixLinearNs1222 →* Equiv.Perm (β → ZMod n) :=
  letI := matrix_linear_eq_lem_120 L n
  { toFun := MulAction.toPerm
    map_one' := Equiv.ext (one_smul MatrixLinearNs1222)
    map_mul' := fun s t => Equiv.ext (mul_smul s t) }

theorem combinatorics_graph_eq_of_zmod_lem_40 (L : TorsionPoints.WittSubspaceNs1120 MatrixLinearNs1222 β) (n : ℕ+) (s : MatrixLinearNs1222) (p : β → ZMod n) :
    pm L n s p = TorsionPoints.matrix_linear_exists_lem_470 n (L.ρ s) *ᵥ p := rfl
end

theorem card_le_lem_432 {β : Type} [Fintype β] [DecidableEq β] (n : ℕ+) [Fact (n : ℕ).Prime]
    (hβ : Fintype.card β ≠ 0) (S : Subgroup (Equiv.Perm (β → ZMod n))) (hS : IsPGroup (n : ℕ) S)
    (h0 : ∀ x ∈ S, x 0 = 0) : ((n : ℕ) : ℕ∞) ≤ (fixedPoints S (β → ZMod n)).encard := by
  have h_step_hyp_42908 : (n : ℕ) ∣ Nat.card (β → ZMod n) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
    exact dvd_pow_self _ hβ
  have h1 : Nat.card (β → ZMod n) % n = Nat.card (fixedPoints S (β → ZMod n)) % n :=
    hS.card_modEq_card_fixedPoints _
  have h_eq_hyp_4166 : (n : ℕ) ∣ Nat.card (fixedPoints S (β → ZMod n)) :=
    Nat.dvd_of_mod_eq_zero (by rw [← h1]; exact Nat.mod_eq_zero_of_dvd h_step_hyp_42908)
  have coeff_ne_zero_of_val_lem : (fixedPoints S (β → ZMod n)).Nonempty := ⟨0, fun x => h0 x.1 x.2⟩
  have hfin : (fixedPoints S (β → ZMod n)).Finite := Set.toFinite _
  haveI := coeff_ne_zero_of_val_lem.to_subtype
  rw [← hfin.cast_ncard_eq, ← Nat.card_coe_set_eq]
  exact_mod_cast Nat.le_of_dvd Nat.card_pos h_eq_hyp_4166

theorem polynomial_rings_exists_lem {K : Ground} {A : AbelianVariety K} {g : ℕ} (Φ : TorsionPoints.MatrixLinearNs718 A g) (n : ℕ+) (s : TorsionPoints.CoreArithmeticNs92 K)
    (h : ∀ P : TorsionPoints.CoreArithmeticNs1034 A, P ^ (n : ℕ) = 1 → TorsionPoints.arithmeticAction s P = P) (p : MatrixLinearNs2372.artinGaloisDef_1040 g → ZMod n) :
    pm Φ.L n s p = p := by
  have e := Φ.law s n p
  rw [h (Φ.t n (ofAdd p)) (((Φ.IsMatrixMatrixExistsPred12 n).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩))] at e
  rw [combinatorics_graph_eq_of_zmod_lem_40]
  exact (ofAdd.injective ((Φ.IsMatrixMatrixExistsPred12 n).1 e)).symm

theorem sum_eq_lem_20 {K : Ground} {A : AbelianVariety K} {g : ℕ} (Φ : TorsionPoints.MatrixLinearNs718 A g) (hg : g ≠ 0) (n : ℕ+)
    (hn : (n : ℕ).Prime) (H : Subgroup (TorsionPoints.CoreArithmeticNs92 K))
    (hs : ∀ s ∈ H, ∃ k : ℕ, ∀ P : TorsionPoints.CoreArithmeticNs1034 A, P ^ (n : ℕ) = 1 → TorsionPoints.arithmeticAction (s ^ (n : ℕ) ^ k) P = P) :
    ((n : ℕ) : ℕ∞) ≤ {P : TorsionPoints.CoreArithmeticNs1034 A | IsOfFinOrder P ∧ ∀ s ∈ H, TorsionPoints.arithmeticAction s P = P}.encard := by
  haveI := Fact.mk hn
  have hG : IsPGroup (n : ℕ) (H.map (pm Φ.L n)) := by
    rintro ⟨x, hx⟩
    obtain ⟨s, h_exp_le_hyp_142, rfl⟩ := Subgroup.mem_map.1 hx
    obtain ⟨k, hk⟩ := hs s h_exp_le_hyp_142
    refine ⟨k, Subtype.ext ?_⟩
    have e : pm Φ.L n (s ^ (n : ℕ) ^ k) = 1 := Equiv.ext (polynomial_rings_exists_lem Φ n _ hk)
    rw [map_pow] at e
    simpa using e
  have hc : Fintype.card (MatrixLinearNs2372.artinGaloisDef_1040 g) ≠ 0 := by
    simp only [MatrixLinearNs2372.artinGaloisDef_1040, Fintype.card_sum, Fintype.card_fin]; omega
  have hinj : Set.InjOn (fun p : MatrixLinearNs2372.artinGaloisDef_1040 g → ZMod n => Φ.t n (ofAdd p))
      (fixedPoints (H.map (pm Φ.L n)) (MatrixLinearNs2372.artinGaloisDef_1040 g → ZMod n)) :=
    fun p _ q _ h => ofAdd.injective ((Φ.IsMatrixMatrixExistsPred12 n).1 h)
  refine (card_le_lem_432 n hc _ hG ?_).trans (hinj.encard_image.symm.le.trans (Set.encard_mono ?_))
  · intro x hx
    obtain ⟨s, -, rfl⟩ := Subgroup.mem_map.1 hx
    rw [combinatorics_graph_eq_of_zmod_lem_40, mulVec_zero]
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨(n : ℕ), n.pos,
      ((Φ.IsMatrixMatrixExistsPred12 n).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)⟩, fun s h_exp_le_hyp_142 => ?_⟩
    have e : pm Φ.L n s p = p := hp ⟨pm Φ.L n s, Subgroup.mem_map_of_mem _ h_exp_le_hyp_142⟩
    rw [combinatorics_graph_eq_of_zmod_lem_40] at e
    show TorsionPoints.arithmeticAction s (Φ.t n (ofAdd p)) = Φ.t n (ofAdd p)
    rw [Φ.law, e]

end TorsionPoints.P.CombinatoricsGraphNs588

open AbelianSetting in
theorem TorsionPoints.P.combinatorics_graph_eq_lem_4596 (hW : TorsionPoints.CMFieldProperties) : TorsionPoints.CombinatoricsGraphNs588 := by
  intro K _ A _ Φ X hT hd l hl hs
  have h := TorsionPoints.P.CombinatoricsGraphNs588.sum_eq_lem_20 Φ hd ⟨l, hl.pos⟩ hl (fixingSubgroup (TorsionPoints.CoreArithmeticNs92 K) {ζ : Algebraic2 | IsOfFinOrder ζ})
    (fun s h_exp_le_hyp_142 => hs s fun ζ hζ => (mem_fixingSubgroup_iff _).1 h_exp_le_hyp_142 ζ hζ)
  have h' : (l : ℕ∞) ≤ _ := h
  have hsub : {P : TorsionPoints.CoreArithmeticNs1034 A | IsOfFinOrder P ∧
        ∀ s ∈ fixingSubgroup (TorsionPoints.CoreArithmeticNs92 K) {ζ : Algebraic2 | IsOfFinOrder ζ}, TorsionPoints.arithmeticAction s P = P} ⊆
      {P : TorsionPoints.CoreArithmeticNs1034 A | IsOfFinOrder P ∧
        ∀ s : Algebraic2 ≃ₐ[K] Algebraic2, (∀ x, TorsionPoints.IsCM x → s x = x) → TorsionPoints.arithmeticAction s P = P} :=
    fun P hP => ⟨hP.1, fun s hs' => hP.2 s ((mem_fixingSubgroup_iff _).2 fun ζ hζ => hs' ζ (hW.1 ζ hζ))⟩
  exact_mod_cast h'.trans ((Set.encard_mono hsub).trans hT.1)
