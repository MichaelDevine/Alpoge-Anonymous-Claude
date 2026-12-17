module
public import Proofs.WittVector.MeasureWittMatrix8
public import Proofs.Measure.MeasureMatrixZmodEq19

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.MeasureMatrixNs21
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs829.AuxNs2881

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ι : ℕ ↪ ℕ) {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {X : AuxNs2134 m Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))}
  {φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ) {ξ : matrixZmodNnrealDef_2 W (m + 1)} {c : Fin (0 + 1) → ℕ → ℝ≥0}

theorem aux_eq_lem_9915 {R : Type*} [CommRing R] (s : R) : matrixDef_314 0 s = 1 := by
  ext i l
  fin_cases i
  fin_cases l
  simp [matrixDef_314]

theorem aux_exists_lem_437 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam)
    (hξ : auxDef_1628 S U lam m ξ)
    (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) (hc : nnrealDef_51 (m + 1) c) :
    ∃ η : aux_sym_3096 p W.M, WittNnrealStruct S ι hφ (X := X) (U := U) ξ c η := by
  have hL : AuxNs2909 (fun ω α => aux_sym_2772 (p := p) (m := m) ι 0 α ω) := by
    have h := aux_lem_18355 (p := p) (m := m) (ι := ι) (1 : aux_sym_2902 p m) (0 + 1)
    simpa [aux_sym_2772, aux_sym_1256.aux_sym_53] using h
  have h_step_19844 : ∀ (v : ZMod (p ^ (m + 1))) (z : Fin (0 + 1) → ZMod (p ^ (m + 1))), aux_sym_8814 v z = z := by
    intro v z
    simp [aux_sym_8814, aux_eq_lem_9915]
  have hst : ∀ n : ℕ, aux_sym_9833.AuxNs5949 n (0 : ℕ → ℝ → ℝ≥0) := fun _ =>
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have aux_sym_6647 : ∀ a : aux_decl_584 0, (∀ i, a i = 0) → ∀ v : ℤ,
      zmodDef_34 S (m + 1) a (fun ω α => aux_sym_2772 ι 0 α ω) v = 0 := by
    intro a ha v
    have ha' : a = 0 := funext ha
    subst ha'
    simp only [zmodDef_34, h_step_19844]
    have h := aux_sym_9833.Cone.eq_of_nnreal_lem_142 S (A := fun _ : Fin (0 + 1) => (0 : ℕ → ℝ → ℝ≥0))
      (fun _ => hst (m + 1)) (0 : ℝ≥0) hL
    simpa using h
  have hdn : (auxDef_3521 hφ (X := X) 0).aux_sym_9054 = 0 :=
    (aux_eq_lem_2641 (r := 0) S ι hφ hU hUI ok hX).1.trans (aux_sym_6647 _ (fun i => by
      fin_cases i; simp) 0)
  have aux_sym_10764 : (auxDef_3521 hφ (X := X) 0).up = 0 := by
    have h := aux_lem_12668 (r := 0) S ι hφ hU hUI ok hX
    rw [aux_sym_6647 (aux_sym_10817 0 (m + 1) (aux_sym_9676 U)) (fun i => by simp [aux_sym_10817]) 0,
      aux_sym_6647 (auxDef_280 0 (m + 1) (aux_sym_9676 U)) (fun i => by simp [auxDef_280]) 0, aux_sym_10020.aux_sym_4274] at h
    exact h
  refine ⟨AuxNs4528.aux_sym_2745 _ (nnrealDef_52 (U := U) (m := m) S ι c), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · show (AuxNs4528.aux_sym_2745 _ _).aux_sym_235 ≠ ⊤
    rw [AuxNs4528.aux_eq_zero_lem_167]
    exact ENNReal.zero_ne_top
  · intro s _
    have h := AuxNs3775.eq_of_nnreal_lem_221 (r := 0) S ι hU hUI hξ hc
    rw [aux_eq_lem_9915] at h
    rw [AuxNs4528.aux_eq_lem_12057, aux_eq_lem_9915]
    exact h
  · rw [aux_sym_10764, AuxNs4528.aux_eq_zero_lem_1836, hdn, aux_sym_10020.aux_eq_zero_lem_1076, neg_zero]
  · rw [hdn, AuxNs4528.aux_eq_zero_lem_1836, aux_sym_10764, aux_sym_10020.aux_eq_zero_lem_1076, neg_zero]
  · rw [aux_sym_10764, hdn]
    simp [AuxNs4528.aux_sym_92, AuxNs4528.aux_eq_zero_lem_167]

end aux_sym_10207.AuxNs829.MeasureMatrixNs21
