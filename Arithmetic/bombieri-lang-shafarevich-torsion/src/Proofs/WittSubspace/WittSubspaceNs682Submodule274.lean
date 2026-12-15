import Proofs.WittSubspace.WittSubspaceNs682SubmoduleStruct36
import Proofs.WittSubspace.WittSubspaceNs682FrameWittMvpolyPoly

noncomputable section
namespace Arithmetic2.FixedDegree.WittSubspaceNs682
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Fintype (card)

private def submoduleDef_274 (K S : Type) [Field K] [CommRing S] [Algebra K S] (n : ℤ) (U : ℕ) :
    Submodule K S :=
  if 0 ≤ n + (U : ℤ) then ⊤ else ⊥

section h_step_hyp_29062
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]

private theorem witt_subspace_prop_lem_516 (p m : ℕ) (μ : Type) :
    SubmoduleStruct36 (mvpolyPolyDef_1098 (μ := μ) p m (submoduleDef_274 K S)) := by
  apply witt_subspace_prop_of_submodule_lem_6
  · intro U a b hab
    unfold submoduleDef_274
    by_cases h : 0 ≤ a + (U : ℤ)
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      exact bot_le
  · simp [submoduleDef_274]
  · intro a b U U'
    unfold submoduleDef_274
    by_cases h : 0 ≤ a + b + ((U + U' : ℕ) : ℤ)
    · rw [if_pos h]
      exact le_top
    · rw [if_neg h]
      by_cases ha : 0 ≤ a + (U : ℤ)
      · have hb : ¬ 0 ≤ b + (U' : ℤ) := by push_cast at h; omega
        rw [if_neg hb, Submodule.mul_bot]
      · rw [if_neg ha, Submodule.bot_mul]

private theorem witt_subspace_mem_lem_338 {p m : ℕ} {μ : Type} {n : ℤ} (hn : 0 ≤ n)
    (f : CoreArithmeticNs16 S fun _ : μ => m + 1) : f ∈ mvpolyPolyDef_1098 p m (submoduleDef_274 K S) n := by
  refine fun d => ?_
  unfold submoduleDef_274
  rw [if_pos (by positivity)]
  exact Submodule.mem_top

private theorem witt_subspace_le_of_coeff_lem {p m : ℕ} {μ : Type} {n : ℤ} {f : CoreArithmeticNs16 S fun _ : μ => m + 1}
    (hf : f ∈ mvpolyPolyDef_1098 p m (submoduleDef_274 K S) n) {d : CombinatoricsGraphNs4 fun _ : μ => m + 1} (hd : f.coeff d ≠ 0) :
    0 ≤ n + (Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : μ => m + 1 => p ^ v.1.2) d : ℤ) := by
  have h := hf d
  unfold submoduleDef_274 at h
  split_ifs at h with h'
  · exact h'
  · exact absurd ((Submodule.mem_bot K).1 h) hd
private theorem witt_subspace_mem_lem_120 {p m : ℕ} {μ : Type} (w : ConvexMeasureNs106 fun _ : μ => m + 1) {n : ℤ}
    (hn : 0 ≤ n + (p : ℤ) ^ w.1.2) :
    (X w : CoreArithmeticNs16 S fun _ : μ => m + 1) ∈ mvpolyPolyDef_1098 p m (submoduleDef_274 K S) n := by
  classical
  refine fun e => ?_
  by_cases he : Finsupp.single w 1 = e
  · subst he
    unfold submoduleDef_274
    rw [if_pos]
    · exact Submodule.mem_top
    · simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using hn
  · rw [MvPolynomial.coeff_X, if_neg he]
    exact zero_mem _
end h_step_hyp_29062

private theorem sum_mem_lem_690 {p m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : ℕ}
    (hΓ : 2 * m + 2 ≤ Γ) (A : Finset κ) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    Finsupp.weight (fun w : ConvexMeasureNs106 fun _ : κ => m + 1 =>
        (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2) I =
      (index p m Γ I : ℤ) + ((∑ a ∈ Aᶜ, absDef_436 p I a : ℕ) : ℤ) := by
  simp only [index, absDef_436, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_comm (s := Aᶜ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : 2 * w.1.2 ≤ Γ := by have : w.1.2 < m + 1 := w.2; omega
  rw [Nat.cast_sub hw, ← Finset.mul_sum]
  rw [Finset.sum_ite_eq]
  by_cases ha : w.1.1 ∈ A
  · rw [if_pos ha, if_neg (by simpa using ha)]
    push_cast
    ring
  · rw [if_neg ha, if_pos (by simpa using ha)]
    push_cast
    ring

private theorem sum_eq_lem_1312 {p m : ℕ} {σ ν : Type} [Fintype ν] [DecidableEq σ]
    [DecidableEq ν] {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ) (I' : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1) :
    Finsupp.weight (fun w : ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1 => (p : ℤ) ^ w.1.2 *
        ((Sum.elim (fun _ => (Γ : ℤ)) (fun _ => (Γ : ℤ) + 1) : σ ⊕ ν → ℤ) w.1.1 - 2 * w.1.2)) I' =
      (index p m Γ I' : ℤ) + ((∑ i, absDef_436 p I' (Sum.inr i) : ℕ) : ℤ) := by
  simp only [index, absDef_436, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : 2 * w.1.2 ≤ Γ := by have : w.1.2 < m + 1 := w.2; omega
  rw [Nat.cast_sub hw, ← Finset.mul_sum]
  obtain ⟨⟨l, j⟩, hj⟩ := w
  cases l with
  | inl s => simp
  | inr i =>
    simp only [Sum.elim_inr, Sum.inr.injEq, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    push_cast
    ring

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

theorem sum_prop_of_witt_mvpoly_lem [DecidableEq σ] [DecidableEq ν] (hSub : CoreArithmeticNs160) {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1)
    (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) (d : CombinatoricsGraphNs4 fun _ : ν × A => m + 1)
    (h : ((ev (CoreArithmeticNs16 S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (wittMvpolyDef_36 ρ x v A)
      (monomial I' 1)).coeff I).coeff d ≠ 0) :
    index p m Γ I' + ∑ i, absDef_436 p I' (Sum.inr i) ≤ index p m Γ I + ∑ a ∈ Aᶜ, absDef_436 p I a +
      Finsupp.weight (fun q : ConvexMeasureNs106 fun _ : ν × A => m + 1 => p ^ q.1.2) d := by
  let Φ : ℤ → Submodule K (CoreArithmeticNs16 S fun _ : ν × A => m + 1) := mvpolyPolyDef_1098 p m (submoduleDef_274 K S)
  have hΦ : SubmoduleStruct36 Φ := witt_subspace_prop_lem_516 p m (ν × A)
  let ω : (ConvexMeasureNs106 fun _ : κ => m + 1) → ℤ := fun w =>
    (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2
  let γ : σ ⊕ ν → ℤ := Sum.elim (fun _ => (Γ : ℤ)) fun _ => (Γ : ℤ) + 1
  have hC : ∀ s : WittVector p (CoreArithmeticNs16 S fun _ : ν × A => m + 1),
      PolynomialRingsNs712 p m Φ ω 0 (WittVector.map (C : _ →+* WittMvpolyPolyStruct18 m S ν κ A) s) := fun s =>
    PolynomialRingsNs712.witt_eq_of_coeff_lem s fun j _ => witt_subspace_mem_lem_338 (by
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
      linarith) _
  have hS : ∀ s : WittVector p S, PolynomialRingsNs712 p m Φ ω 0 (WittVector.map (algebraMap S (WittMvpolyPolyStruct18 m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap S (WittMvpolyPolyStruct18 m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap S (CoreArithmeticNs16 S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have hK : ∀ s : WittVector p K, PolynomialRingsNs712 p m Φ ω 0 (WittVector.map (algebraMap K (WittMvpolyPolyStruct18 m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap K (WittMvpolyPolyStruct18 m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap K (CoreArithmeticNs16 S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have h_mem_hyp_1450 : ∀ a ∈ A, PolynomialRingsNs712 p m Φ ω Γ (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) (CoreArithmeticNs16 S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine PolynomialRingsNs712.threeSiteGhzOrWittVar hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_pos ha, add_zero]
  have h_step_hyp_39092 : ∀ a ∉ A, PolynomialRingsNs712 p m Φ ω (Γ + 1) (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) (CoreArithmeticNs16 S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine PolynomialRingsNs712.threeSiteGhzOrWittVar hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_neg ha]
    exact le_of_eq (by ring)
  have h_step_hyp_37278 : ∀ a, PolynomialRingsNs712 p m Φ ω Γ (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) (CoreArithmeticNs16 S fun _ : ν × A => m + 1) a) := by
    intro a
    by_cases ha : a ∈ A
    · exact h_mem_hyp_1450 a ha
    · exact PolynomialRingsNs712.mono hΦ (by omega) (h_step_hyp_39092 a ha)
  have h_step_hyp_48474 : ∀ l, PolynomialRingsNs712 p m Φ ω Γ (wittWittMatrixDef v A l) := by
    intro l
    refine PolynomialRingsNs712.core_arithmetic_prop_lem_8 hSub hΦ _ _ fun a _ => ?_
    exact PolynomialRingsNs712.mono hΦ (by omega) (PolynomialRingsNs712.mul hSub hΦ (hS (v l a)) (h_step_hyp_37278 a))
  have hx : ∀ l, PolynomialRingsNs712 p m Φ ω 0 (WittVector.map (algebraMap S (WittMvpolyPolyStruct18 m S ν κ A)) (x l)) := fun l => hS _
  have h_step_hyp_43010 : ∀ q, PolynomialRingsNs712 p m Φ ω 1 (WittVector.map (C : _ →+* WittMvpolyPolyStruct18 m S ν κ A)
      (wittWittMvpolyDef_14 (m := m) ρ x v A q)) := by
    intro q
    refine PolynomialRingsNs712.witt_eq_of_coeff_lem _ fun j hj => ?_
    have hj' : j < m + 1 := by omega
    simp only [wittWittMvpolyDef_14, WittVector.coeff_mk, dif_pos hj']
    refine witt_subspace_mem_lem_120 _ ?_
    show (0 : ℤ) ≤ _ + (p : ℤ) ^ j
    have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
    nlinarith
  have h_step_hyp_29500 : ∀ l, PolynomialRingsNs712 p m Φ ω (γ l) (wittMvpolyDef_36 ρ x v A l) := by
    rintro (s | i)
    · exact h_step_hyp_48474 (.inl s)
    · have hT := (PolynomialRingsNs712.deriv_sum_eq_of_mvpoly_poly_lem_4 hSub hΦ (WittVector.map (algebraMap K (WittMvpolyPolyStruct18 m S ν κ A)))
        (fun l => WittVector.map (algebraMap S (WittMvpolyPolyStruct18 m S ν κ A)) (x l)) (wittWittMatrixDef v A) hK hx
        (Int.natCast_nonneg Γ) h_step_hyp_48474 (ρ i)).2
      show PolynomialRingsNs712 p m Φ ω ((Γ : ℤ) + 1) (_ + _ + _)
      refine (PolynomialRingsNs712.add hSub hΦ (PolynomialRingsNs712.add hSub hΦ (PolynomialRingsNs712.mono hΦ (by omega) hT) ?_).1 ?_).1
      · refine PolynomialRingsNs712.core_arithmetic_prop_lem_8 hSub hΦ _ _ fun a ha => ?_
        have h0 : PolynomialRingsNs712 p m Φ ω 0 (∑ l, eval₂ (WittVector.map (algebraMap K (WittMvpolyPolyStruct18 m S ν κ A)))
            (fun l => WittVector.map (algebraMap S (WittMvpolyPolyStruct18 m S ν κ A)) (x l)) (pderiv l (ρ i)) *
              WittVector.map (algebraMap S (WittMvpolyPolyStruct18 m S ν κ A)) (v l a)) :=
          PolynomialRingsNs712.core_arithmetic_prop_lem_8 hSub hΦ _ _ fun l _ =>
            PolynomialRingsNs712.mono hΦ (by omega) (PolynomialRingsNs712.mul hSub hΦ (PolynomialRingsNs712.eval hSub hΦ _ _ hK hx _) (hS _))
        exact PolynomialRingsNs712.mono hΦ (by omega) (PolynomialRingsNs712.mul hSub hΦ h0 (h_step_hyp_39092 a (Finset.mem_compl.1 ha)))
      · refine PolynomialRingsNs712.core_arithmetic_prop_lem_8 hSub hΦ _ _ fun a _ => ?_
        exact PolynomialRingsNs712.mono hΦ (by omega) (PolynomialRingsNs712.mul hSub hΦ (h_step_hyp_43010 (i, a)) (h_mem_hyp_1450 a a.2))
  have hM := PolynomialRingsNs712.mvpoly_poly_supp_le_lem hSub hΦ γ (wittMvpolyDef_36 ρ x v A) h_step_hyp_29500 I' I
  have h0 := witt_subspace_le_of_coeff_lem hM h
  rw [sum_mem_lem_690 hΓ A I, sum_eq_lem_1312 hΓ I'] at h0
  omega

end Arithmetic2.FixedDegree.WittSubspaceNs682
