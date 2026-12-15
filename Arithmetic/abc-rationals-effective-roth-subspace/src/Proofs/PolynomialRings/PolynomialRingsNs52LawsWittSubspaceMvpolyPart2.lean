import Proofs.PolynomialRings.PolynomialRingsNs52PolynomialRingsNs906Part2

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
open Arithmetic2 MvPolynomial Arithmetic2.V.EffectiveForm PolynomialRingsNs1930.AbelianHeightsNs338
open Fintype (card)

namespace PolynomialRingsLawsNs

section Laws
variable {ι : Type} (hB : CombinatoricsGraphNs518)
include hB

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  (hB ι ι g g' P 0).1 hg h

theorem mvpoly_poly_le_lem_90 (g : ℕ) : Bounded2 g (0 : MvPolynomial ι ℤ) := (hB ι ι g g 0 0).2.1

theorem mvpoly_poly_inj_le_lem_8 (i : ι) : Bounded2 1 (X i : MvPolynomial ι ℤ) := (hB ι ι 1 1 0 0).2.2.1 i

theorem mvpoly_poly_prop_lem_78 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    Bounded2 g (m : MvPolynomial ι ℤ) := by
  rw [← eq_intCast C m]
  exact (hB ι ι g g 0 0).2.2.2.1 m hm

theorem mvpoly_poly_eq_lem_34 (g : ℕ) : Bounded2 g (1 : MvPolynomial ι ℤ) := by
  simpa using mvpoly_poly_prop_lem_78 hB (g := g) 1 (by simpa using Nat.one_le_two_pow)

theorem mvpoly_poly_tot_deg_eq_lem_20 {g : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded2 g P) : Bounded2 g (-P) :=
  (hB ι ι g g P 0).2.2.2.2.1 h

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1126 {g : ℕ} {P Q : MvPolynomial ι ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g Q) :
    Bounded2 (g + 1) (P + Q) :=
  (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ

theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {g g' : ℕ} {P Q : MvPolynomial ι ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  (hB ι ι g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem polynomial_rings_prop_of_mvpoly_poly_lem_318 {g : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded2 g P) (k : ℕ) :
    Bounded2 (k * g) (P ^ k) :=
  (hB ι ι g g P 0).2.2.2.2.2.2.2.1 h k

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1092 {κ : Type} {n g : ℕ} (M : Matrix κ (Fin n) (MvPolynomial ι ℤ))
    (hM : ∀ l j, Bounded2 g (M l j))
    (τ : Fin n → κ) (i : Fin (n + 1)) : Bounded2 (n * (g + n)) (lead M τ i) := by
  have h := (hB ι (Fin i) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)) fun _ _ => hM _ _
  rw [Fintype.card_fin] at h
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.is_lt
  exact witt_subspace_prop_of_mvpoly_poly_lem_190 hB h (Nat.mul_le_mul hi (Nat.add_le_add_left hi g))
end Laws

variable {σ : Type} [DecidableEq σ] {s s' r r' W : ℕ} (hB : CombinatoricsGraphNs518)
include hB

theorem polynomial_rings_prop_lem_2030 (κ : ComplexAnalyticNs64 σ s s' r) (hL : κ.IsLinearRecurrenceEqZeroPred W) (l : σ ⊕ Fin r) (c : Fin (s + r)) :
    Bounded2 (W + 2) (κ.forms (mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r') l c) := by
  have hcol : ∀ l, Bounded2 1 (Fin.append ((mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r').V l)
      (fun j => if l = .inr j then (1 : MvPolynomial (ConvexMeasureStruct (σ ⊕ Fin r) s s' r') ℤ) else 0) c) := by
    intro l
    induction c using Fin.addCases with
    | left a => rw [Fin.append_left]; exact mvpoly_poly_inj_le_lem_8 hB _
    | right j =>
      rw [Fin.append_right]
      split_ifs
      · exact mvpoly_poly_eq_lem_34 hB 1
      · exact mvpoly_poly_le_lem_90 hB 1
  have he : ∀ l, Bounded2 W ((κ.e l : ℤ) : MvPolynomial (ConvexMeasureStruct (σ ⊕ Fin r) s s' r') ℤ) := fun l =>
    mvpoly_poly_prop_lem_78 hB _ ((hL.1 l).trans Nat.lt_two_pow_self.le)
  simp only [ComplexAnalyticNs64.forms]
  split_ifs
  · rw [sub_eq_add_neg]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_1126 hB (polynomial_rings_prop_of_mvpoly_poly_lem_300 hB (he _) (hcol _))
        (mvpoly_poly_tot_deg_eq_lem_20 hB (polynomial_rings_prop_of_mvpoly_poly_lem_300 hB (he _) (hcol _)))
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 hB (hcol l) (by omega)

theorem polynomial_rings_prop_lem_510 (κ : ComplexAnalyticNs64 σ s s' r) (hL : κ.IsLinearRecurrenceEqZeroPred W) :
    (∀ i, Bounded2 ((s + r) * (W + 2 + (s + r))) (κ.wittSubspaceDef_14 (mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r') i)) ∧
    ∀ i l, Bounded2 ((s + r) * (W + 2 + (s + r)))
        (mvpolyPolyMvpolyDef (κ.forms (mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r')) κ.τ i l) :=
  ⟨fun i => polynomial_rings_prop_of_mvpoly_poly_lem_1092 hB _ (polynomial_rings_prop_lem_2030 hB κ hL) _ i,
    fun i _ => polynomial_rings_prop_of_mvpoly_poly_lem_1092 hB _ (polynomial_rings_prop_lem_2030 hB κ hL) _ i.succ⟩

omit [DecidableEq σ] in
theorem polynomial_rings_prop_lem_278 (κ : ComplexAnalyticNs64 σ s s' r) :
    Bounded2 (s' * (1 + s')) (κ.ArtinGaloisStruct12 (mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r')) := by
  have h := (hB (ConvexMeasureStruct (σ ⊕ Fin r) s s' r') (Fin s') 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i j => (mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r').A (κ.B i) j) fun _ _ =>
        mvpoly_poly_inj_le_lem_8 hB _
  rwa [Fintype.card_fin] at h

omit [DecidableEq σ] in
theorem matrix_eq_lem_2572 (κ : ComplexAnalyticNs64 σ s s' r) (a : Fin r') (l : σ ⊕ Fin r) :
    Bounded2 ((s' + 1) * (1 + (s' + 1))) (lead
      (Matrix.of fun l' => Fin.snoc (α := fun _ => MvPolynomial (ConvexMeasureStruct (σ ⊕ Fin r) s s' r') ℤ)
        ((mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r').A l') ((mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r').ν l' a))
            (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l) (Fin.last _)) := by
  refine polynomial_rings_prop_of_mvpoly_poly_lem_1092 hB _ (fun l' j => ?_) _ _
  induction j using Fin.lastCases with
  | last => simp only [Matrix.of_apply, Fin.snoc_last]; exact mvpoly_poly_inj_le_lem_8 hB _
  | cast j => simp only [Matrix.of_apply, Fin.snoc_castSucc]; exact mvpoly_poly_inj_le_lem_8 hB _

theorem core_arithmetic_le_lem_104 [Fintype σ] (κ : ComplexAnalyticNs64 σ s s' r) (D l' : ℕ) (hs : s' ≤ s + r)
    (hN : card (σ ⊕ Fin r) = s + r)
    (hL : κ.IsLinearRecurrenceEqZeroPred W) :
    let z := mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r'
    let b := polynomialRingsDef_1238 (s + r) W D l'
    (∀ i, Bounded2 b (κ.wittSubspaceDef_14 z i)) ∧ Bounded2 b (κ.ArtinGaloisStruct12 z) ∧
      (∀ i, Bounded2 b (κ.wittSubspaceDef_20 z i).1 ∧ Bounded2 b (κ.wittSubspaceDef_20 z i).2.1) ∧
      Bounded2 b (κ.wittSubspaceDef_534 z D W l').1 ∧ Bounded2 b (κ.wittSubspaceDef_534 z D W l').2.1 := by
  intro z b
  set N := s + r with h_step_hyp_57466
  have hQ : (N + 2) * (W + N + 2) ≤ b := Nat.le_mul_of_pos_right _ (by omega)
  have hP : N * (W + 2 + N) ≤ b := le_trans (Nat.mul_le_mul (by omega) (by omega)) hQ
  have h1 : 1 ≤ b := le_trans (by nlinarith) hQ
  have hbase : s' * (1 + s') ≤ b := le_trans (Nat.mul_le_mul hs (by omega)) hP
  have h_step_hyp_30400 : W + (s' + 1) * (1 + (s' + 1)) ≤ b := by
    have : (s' + 1) * (1 + (s' + 1)) ≤ (N + 2) * (N + 2) := Nat.mul_le_mul (by omega) (by omega)
    exact le_trans (by nlinarith) hQ
  have h_eq_hyp_6764 : N + N * (W + 2 + N) ≤ b := le_trans (by nlinarith) hQ
  have h_eq_hyp_1620 : D * (N * 1) + l' * (N * (W + 2 + N)) ≤ b := by
    have h2 : N * (W + 2 + N) ≤ (N + 2) * (W + N + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : N * 1 ≤ (N + 2) * (W + N + 2) := by nlinarith
    have hb : b = (N + 2) * (W + N + 2) * (D + l' + 2) := rfl
    rw [hb]
    nlinarith [Nat.mul_le_mul_left D h3, Nat.mul_le_mul_left l' h2]
  have hden : l' * (N * (W + 2 + N)) ≤ b := le_trans (by omega) h_eq_hyp_1620
  obtain ⟨h_step_hyp_48218, artin_galois_exists_of_submodule_matrix_lem⟩ := polynomial_rings_prop_lem_510 (r' := r') hB κ hL
  have matrix_linear_le_lem_796 : Bounded2 b (1 : MvPolynomial (ConvexMeasureStruct (σ ⊕ Fin r) s s' r') ℤ) := mvpoly_poly_eq_lem_34 hB b
  have hx : ∀ l, Bounded2 b (z.x l) := fun l => witt_subspace_prop_of_mvpoly_poly_lem_190 hB (mvpoly_poly_inj_le_lem_8 hB _) h1
  refine ⟨fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 hB (h_step_hyp_48218 i) hP, witt_subspace_prop_of_mvpoly_poly_lem_190 hB (polynomial_rings_prop_lem_278 hB κ) hbase, fun i =>
      ?_, ?_, ?_⟩
  · rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | _ | j
    · exact ⟨matrix_linear_le_lem_796, matrix_linear_le_lem_796⟩
    · exact ⟨hx l, matrix_linear_le_lem_796⟩
    · exact ⟨matrix_linear_le_lem_796, hx l⟩
    · exact ⟨mvpoly_poly_le_lem_90 hB b, matrix_linear_le_lem_796⟩
    · refine ⟨?_, witt_subspace_prop_of_mvpoly_poly_lem_190 hB (h_step_hyp_48218 _) hP⟩
      dsimp only [ComplexAnalyticNs64.wittSubspaceDef_20]
      split_ifs
      · exact witt_subspace_prop_of_mvpoly_poly_lem_190 hB (artin_galois_exists_of_submodule_matrix_lem _ _) hP
      · exact mvpoly_poly_le_lem_90 hB b
    · refine ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 hB (polynomial_rings_prop_of_mvpoly_poly_lem_300 hB (g := W) ?_ (matrix_eq_lem_2572 hB κ a l)) h_step_hyp_30400,
        witt_subspace_prop_of_mvpoly_poly_lem_190 hB (polynomial_rings_prop_lem_278 hB κ) hbase⟩
      split_ifs
      · exact mvpoly_poly_prop_lem_78 hB _ ((hL.1 _).trans Nat.lt_two_pow_self.le)
      · exact mvpoly_poly_eq_lem_34 hB W
    · refine ⟨?_, witt_subspace_prop_of_mvpoly_poly_lem_190 hB (h_step_hyp_48218 _) hP⟩
      dsimp only [ComplexAnalyticNs64.wittSubspaceDef_20]
      split_ifs
      · exact mvpoly_poly_le_lem_90 hB b
      · exact witt_subspace_prop_of_mvpoly_poly_lem_190 hB (artin_galois_exists_of_submodule_matrix_lem _ _) hP
    · exact ⟨matrix_linear_le_lem_796, matrix_linear_le_lem_796⟩
    · refine ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 hB (h_step_hyp_48218 _) hP,
          witt_subspace_prop_of_mvpoly_poly_lem_190 hB (polynomial_rings_prop_of_mvpoly_poly_lem_300 hB (g := N) ?_ (h_step_hyp_48218 _)) h_eq_hyp_6764⟩
      split_ifs
      · have h := mvpoly_poly_prop_lem_78 hB (ι := ConvexMeasureStruct (σ ⊕ Fin r) s s' r') (g := N) (2 ^ N) (by simp)
        push_cast at h
        exact h
      · exact mvpoly_poly_eq_lem_34 hB N
  · have mvpoly_poly_tot_deg_le_lem_206 := ((hB (ConvexMeasureStruct (σ ⊕ Fin r) s s' r') (σ ⊕ Fin r) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ (fun l => z.x l) fun l _ => mvpoly_poly_inj_le_lem_8 hB _).2
    rw [Finset.card_univ, hN] at mvpoly_poly_tot_deg_le_lem_206
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 hB (polynomial_rings_prop_of_mvpoly_poly_lem_300 hB (polynomial_rings_prop_of_mvpoly_poly_lem_318 hB mvpoly_poly_tot_deg_le_lem_206 D)
        (polynomial_rings_prop_of_mvpoly_poly_lem_318 hB (h_step_hyp_48218 _) l')) h_eq_hyp_1620
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 hB (polynomial_rings_prop_of_mvpoly_poly_lem_318 hB (h_step_hyp_48218 _) l') hden

end PolynomialRingsLawsNs

theorem polynomial_rings_eq_lem_6874 : PolynomialRingsLawsNs := by
  intro hB σ _ _ s s' r r' D W l' κ hs hL
  have hN : card (σ ⊕ Fin r) = s + r := by
    simpa using (Fintype.card_congr κ.τ).symm
  have hN' : card σ + r = s + r := by simpa using hN
  rw [hN']
  exact PolynomialRingsLawsNs.core_arithmetic_le_lem_104 hB κ D l' (by omega) hN hL

end ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
