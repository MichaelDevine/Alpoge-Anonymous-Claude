module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues
open MvPolynomial

namespace PolynomialRingsNs2140

def IsTensorLiouvillePropPred8 (a b : ℤ) : Fin 2 → BinaryPolynomial := ![C (a : ℚ) * X 0, C (b : ℚ) * X 1]

theorem polynomial_rings_eq_lem_2630 (a b : ℤ) (ha : a * a = 1) (hb : b * b = 1) :
    (aeval (IsTensorLiouvillePropPred8 a b)).comp (aeval (IsTensorLiouvillePropPred8 a b)) = AlgHom.id ℚ BinaryPolynomial := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp only [IsTensorLiouvillePropPred8]
    simp only [map_intCast, Fin.isValue, aeval_eq_bind₁, Fin.zero_eta, AlgHom.coe_comp,
      Function.comp_apply, bind₁_X_right, Matrix.cons_val_zero, map_mul, AlgHom.coe_id, id_eq,
      ← mul_assoc]
    rw [← Int.cast_mul, ha, Int.cast_one, one_mul]
  · simp only [IsTensorLiouvillePropPred8]
    simp only [map_intCast, Fin.isValue, aeval_eq_bind₁, Fin.mk_one, AlgHom.coe_comp,
      Function.comp_apply, bind₁_X_right, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul,
      AlgHom.coe_id, id_eq, ← mul_assoc]
    rw [← Int.cast_mul, hb, Int.cast_one, one_mul]

def polynomialRingsDef_780 (a b : ℤ) (ha : a * a = 1) (hb : b * b = 1) : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial :=
  AlgEquiv.ofAlgHom (aeval (IsTensorLiouvillePropPred8 a b)) (aeval (IsTensorLiouvillePropPred8 a b))
    (polynomial_rings_eq_lem_2630 a b ha hb) (polynomial_rings_eq_lem_2630 a b ha hb)

theorem polynomial_rings_eq_lem_5834 (a b : ℤ) (ha : a * a = 1) (hb : b * b = 1) (z : ℚ × ℚ) :
    CombinatoricsGraphNs350 (polynomialRingsDef_780 a b ha hb) z = ((a : ℚ) * z.1, (b : ℚ) * z.2) := by
  simp [CombinatoricsGraphNs350, polynomialRingsDef_780, ev, IsTensorLiouvillePropPred8]

theorem polynomial_rings_prop_lem_626 {f : BinaryPolynomial} {S S' : Set (ℚ × ℚ)} (hS : S ⊆ S') (h : WittSubspaceNs904 f S) :
    WittSubspaceNs904 f S' := by
  rcases h with ⟨σ, c₀, h0, hd, hl⟩ | h_step_hyp_14172 | ⟨hq, hb⟩
  · refine Or.inl ⟨σ, c₀, h0, hd, fun c hc => ?_⟩
    obtain ⟨t₀, ht⟩ := hl c hc
    exact ⟨t₀, fun t h_ne_hyp_304 => hS (ht t h_ne_hyp_304)⟩
  · exact Or.inr (Or.inl h_step_hyp_14172)
  · refine Or.inr (Or.inr ⟨hq, fun ⟨M, b, hM, hb'⟩ => hb ⟨M, b, hM, fun z hz => hb' z (hS hz)⟩⟩)

theorem tot_deg_le_of_deg_lem {g : BinaryPolynomial} (h : g.degreeOf 0 ≤ 1) : WittSubspaceNs904 g Set.univ :=
  Or.inl ⟨AlgEquiv.refl, 0, by simp [CombinatoricsGraphNs350, ev], h, fun _ _ => ⟨0, fun _ _ => trivial⟩⟩

theorem abs_eq_of_tot_deg_lem (hL : IsDegTotDegLePred) {g : BinaryPolynomial} (h : g.totalDegree ≤ 2) : WittSubspaceNs904 g Set.univ := by
  rcases hL g Set.univ h fun _ => ⟨0, fun _ _ _ => trivial⟩ with hl | ht | hd
  · exact Or.inl hl
  · exact Or.inr (Or.inl ht)
  · exact tot_deg_le_of_deg_lem hd

theorem polynomial_rings_prop_lem_62 (hT : IsMatrixLinearExistsPred6) (hL : IsDegTotDegLePred) (hM : Quantitative) (f : BinaryPolynomial) (a b : ℤ) (ha : a * a = 1)
    (hb : b * b = 1) : WittSubspaceNs904 f Set.univ ∨ IsAbsEqZeroPred28 f (CombinatoricsGraphNs350 (polynomialRingsDef_780 a b ha hb) '' CoreArithmeticNs2110) := by
  have ha' : (a : ℚ) * a = 1 := by exact_mod_cast ha
  have hb' : (b : ℚ) * b = 1 := by exact_mod_cast hb
  set σ := polynomialRingsDef_780 a b ha hb
  have h0 : CombinatoricsGraphNs350 σ 0 = 0 := by simp [σ, polynomial_rings_eq_lem_5834]
  have h_step_hyp_32562 : WittSubspaceNs904 (σ f) Set.univ → WittSubspaceNs904 f Set.univ := fun h =>
    (hT σ f Set.univ h0).2.2.2.2.2.1 (by simpa using h)
  rcases le_or_gt (σ f).totalDegree 2 with hd | hd
  · exact Or.inl (h_step_hyp_32562 (abs_eq_of_tot_deg_lem hL hd))
  rcases hM (σ f) hd with hs | hs
  · refine Or.inr ((hT σ f CoreArithmeticNs2110 h0).2.2.2.2.2.2 (fun z => ⟨(a * z.1, b * z.2), ?_⟩) hs)
    simp only [σ, polynomial_rings_eq_lem_5834]
    push_cast
    rw [← mul_assoc, ← mul_assoc, ha', hb', one_mul, one_mul]
  · exact Or.inl (h_step_hyp_32562 (polynomial_rings_prop_lem_626 (Set.subset_univ _) hs))

theorem abs_le_lem_496 (a b : ℤ) (ha : a * a = 1) (hb : b * b = 1) :
    {z : ℚ × ℚ | 0 ≤ (a : ℚ) * z.1 ∧ 0 ≤ (b : ℚ) * z.2} ⊆ CombinatoricsGraphNs350 (polynomialRingsDef_780 a b ha hb) '' CoreArithmeticNs2110 := by
  have ha' : (a : ℚ) * a = 1 := by exact_mod_cast ha
  have hb' : (b : ℚ) * b = 1 := by exact_mod_cast hb
  intro z hz
  refine ⟨((a : ℚ) * z.1, (b : ℚ) * z.2), hz, ?_⟩
  rw [polynomial_rings_eq_lem_5834, ← mul_assoc, ← mul_assoc, ha', hb', one_mul, one_mul]

end PolynomialRingsNs2140

open PolynomialRingsNs2140 in
theorem abs_le_lem_854 : IsPolynomialRingsEqPred1432 := by
  intro hS hT hL hM f
  have key : ∀ a b : ℤ, a * a = 1 → b * b = 1 →
      WittSubspaceNs904 f Set.univ ∨ IsAbsEqZeroPred28 f {z : ℚ × ℚ | 0 ≤ (a : ℚ) * z.1 ∧ 0 ≤ (b : ℚ) * z.2} :=
    fun a b ha hb =>
      (polynomial_rings_prop_lem_62 hT hL hM f a b ha hb).imp_right ((hS f).1 _ _ (abs_le_lem_496 a b ha hb))
  rcases key 1 1 (by norm_num) (by norm_num) with h₁ | h₁
  · exact Or.inr h₁
  rcases key 1 (-1) (by norm_num) (by norm_num) with h₂ | h₂
  · exact Or.inr h₂
  rcases key (-1) 1 (by norm_num) (by norm_num) with h₃ | h₃
  · exact Or.inr h₃
  rcases key (-1) (-1) (by norm_num) (by norm_num) with h₄ | h₄
  · exact Or.inr h₄
  have hu := (hS f).2.1 _ _ ((hS f).2.1 _ _ ((hS f).2.1 _ _ h₁ h₂) h₃) h₄
  refine Or.inl ((hS f).1 _ _ (fun z _ => ?_) hu)
  rcases le_total 0 z.1 with h | h <;> rcases le_total 0 z.2 with h' | h' <;> simp [h, h']

end Arithmetic2.Deduction.BinaryValues
