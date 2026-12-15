module
public import Proofs.CoreArithmetic.MatrixLinearNs8CoreArithmeticEqPart2
public import Proofs.PolynomialRings.MatrixLinearNs8PolynomialRings136
public import Proofs.MatrixLinear.MatrixLinearNs24MvpolyPolyIdeal
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MatrixLinearNs8

namespace MatrixLinearNs8.MatrixLinearNs2248

variable {ι B : Type} [CommRing B] (C : MatrixLinearNs2248 ι B)

structure MvpolyPolyStruct42 (𝔞 : Ideal (MvPolynomial ι B)) : Prop where
  rank_zero : C.rank 0 = 1
  prop_fld_506 : ∀ k, C.twist 0 k = 0
  mvpoly_poly_fld_2 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
    (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞

def IsLinearRecurrenceLePred18 (r t : ℕ) : Prop := ∀ j ≤ r, ∀ l, C.twist j l ≤ t

end MatrixLinearNs8.MatrixLinearNs2248

namespace ExplicitInequalities

def linearRecurrenceDef_70 (t r : ℕ) : ℕ := t + 1 - r

def LinearRecurrenceNs76 (n₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (B ι : Type) [CommRing B] [Fintype ι] [LinearOrder ι] (C : MatrixLinearNs2248 ι B)
    (𝔞 : Ideal (MvPolynomial ι B)) (t : ℕ) (d₀ : ℤ), C.MvpolyPolyStruct42 𝔞 →
    (∀ j, j + 2 ≤ Fintype.card ι → C.IsMatrixLinearExistsPred138 j d₀) → C.IsLinearRecurrenceLePred18 (Fintype.card ι) t →
    (∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) →
    ∀ (B' ν : Type) [CommRing B'] [Algebra B B'] (q m : ℕ), n₀ t (Fintype.card ι) ≤ m →
      WittSubspaceVanishingNs2 (mvpolyPolyMvpolyDef_116 𝔞 (ν →₀ B')) (mvpolyPolySubmoduleDef_4 𝔞 (ν →₀ B')) q m

theorem computable_eq_lem_156 : Primrec₂ linearRecurrenceDef_70 :=
  Primrec.nat_sub.comp (Primrec.succ.comp Primrec.fst) Primrec.snd

theorem computable_le_lem_14 : Computable₂ linearRecurrenceDef_70 := computable_eq_lem_156.to_comp

theorem LinearRecurrenceNs76.mono {n₀ n₁ : ℕ → ℕ → ℕ} (h : LinearRecurrenceNs76 n₀)
    (hn : ∀ t r, n₀ t r ≤ n₁ t r) : LinearRecurrenceNs76 n₁ :=
  fun B ι _ _ _ C 𝔞 t d₀ hC hex h_step_hyp_57022 hloc B' ν _ _ q m hm =>
    h B ι C 𝔞 t d₀ hC hex h_step_hyp_57022 hloc B' ν q m ((hn _ _).trans hm)

section

variable {B ι : Type} [CommRing B] {C : MatrixLinearNs2248 ι B}

theorem linear_recurrence_exists_lem_52 (C : MatrixLinearNs2248 ι B) (r : ℕ) : ∃ t, C.IsLinearRecurrenceLePred18 r t := by
  refine ⟨(Finset.range (r + 1)).sup fun j => Finset.univ.sup fun l => (C.twist j l).toNat,
    fun j hj l => (Int.self_le_toNat _).trans (Int.ofNat_le.mpr ?_)⟩
  exact (Finset.le_sup (f := fun l => (C.twist j l).toNat) (Finset.mem_univ l)).trans
    (Finset.le_sup (f := fun j => Finset.univ.sup fun l => (C.twist j l).toNat)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

theorem linear_recurrence_prop_lem_38 {j : ℕ}
    (h : ∀ v, (C.diff j).mulVec v = 0 → ∃ u, (C.diff (j + 1)).mulVec u = v) (d₀ : ℤ) :
    C.IsMatrixLinearExistsPred138 j d₀ :=
  fun _ _ v _ core_arithmetic_eq_lem_15176 => h v core_arithmetic_eq_lem_15176

variable [Fintype ι] [LinearOrder ι] [Nonempty ι] {𝔞 : Ideal (MvPolynomial ι B)} {t : ℕ} {d₀ : ℤ}

theorem linear_recurrence_prop_of_card_lem_6 (hex : ∀ j, j + 2 ≤ Fintype.card ι → C.IsMatrixLinearExistsPred138 j d₀)
    (h_step_hyp_57022 : C.IsLinearRecurrenceLePred18 (Fintype.card ι) t) {m : ℤ} (hm : t < m + Fintype.card ι) (n : ℕ) :
    C.IsMatrixLinearExistsPred28 0 n m := by
  rcases le_or_gt n (Fintype.card ι) with hn | hn
  · exact core_arithmetic_eq_lem_22278 ι B C n m d₀ hn (fun j hj => hex j (by omega))
      fun l => (h_step_hyp_57022 _ (Nat.sub_le _ _) l).trans_lt hm
  · exact polynomial_rings_prop_of_card_lem_4 C n m hn

theorem linear_recurrence_prop_of_ideal_card_lem (hC : C.MvpolyPolyStruct42 𝔞)
    (hex : ∀ j, j + 2 ≤ Fintype.card ι → C.IsMatrixLinearExistsPred138 j d₀)
    (h_step_hyp_57022 : C.IsLinearRecurrenceLePred18 (Fintype.card ι) t)
    (hloc : ∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) {m : ℤ}
    (hm : t < m + Fintype.card ι) : Module.Flat B (C.IsMatrixLinearIffPred80 m) :=
  matrix_linear_eq_lem_7288 core_arithmetic_eq_lem_898 ι B C m
    (fun n _ => linear_recurrence_prop_of_card_lem_6 hex h_step_hyp_57022 hm n)
    fun J matrix_eq_zero_lem_168 => matrix_linear_eq_lem_7134 ι B C 𝔞 hC.prop_fld_506 hC.mvpoly_poly_fld_2 hloc J matrix_eq_zero_lem_168 m

theorem linear_recurrence_prop_of_ideal_card_lem_2 (hC : C.MvpolyPolyStruct42 𝔞)
    (hex : ∀ j, j + 2 ≤ Fintype.card ι → C.IsMatrixLinearExistsPred138 j d₀)
    (h_step_hyp_57022 : C.IsLinearRecurrenceLePred18 (Fintype.card ι) t)
    (hloc : ∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c))))
    {R : Type} [CommRing R] (φ : B →+* R) (q : ℕ) {m : ℕ}
    (hm : linearRecurrenceDef_70 t (Fintype.card ι) ≤ m) : MatrixLinearNs24.IsMvpolyPolyPropPred98 (𝔞.map (map φ)) q m := by
  let _ := φ.toAlgebra
  have hex' : ∀ j, j + 2 ≤ Fintype.card ι →
      (C.injDef φ).IsMatrixLinearExistsPred138 j (max d₀ (t + 1 - Fintype.card ι)) := fun j hj =>
    core_arithmetic_eq_lem_25690 ι B R C _ (Fintype.card ι - 1)
      (fun i hi d hd => hex i (by omega) d ((le_max_left _ _).trans hd))
      (fun d hd => linear_recurrence_prop_of_ideal_card_lem hC hex h_step_hyp_57022 hloc
        (by have := (le_max_right _ _).trans hd; omega)) j (by omega)
  exact combinatorics_graph_eq_lem_200 ι R (C.injDef φ) (𝔞.map (map φ)) hC.rank_zero
    hC.prop_fld_506 (mvpoly_poly_eq_lem_2064 ι B R φ C 𝔞 hC.mvpoly_poly_fld_2) q m
    (linear_recurrence_prop_of_card_lem_6 hex' h_step_hyp_57022 (by unfold linearRecurrenceDef_70 at hm; omega) q)

end

theorem card_abs_eq_lem_26 : LinearRecurrenceNs76 linearRecurrenceDef_70 := by
  intro B ι _ _ _ C 𝔞 t d₀ hC hex h_step_hyp_57022 hloc B' ν _ _ q m hm
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine submodule_eq_lem_194 ι B B' ν 𝔞 q m ?_
    rw [Fintype.card_eq_zero, linearRecurrenceDef_70] at hm
    omega
  exact matrix_linear_eq_lem_7122 ι B B' ν 𝔞 q m
    (linear_recurrence_prop_of_ideal_card_lem_2 hC hex h_step_hyp_57022 hloc (algebraMap B B') q hm)

theorem ideal_eq_lem_378 : LinearRecurrenceNs76 fun t _ => t + 1 :=
  card_abs_eq_lem_26.mono fun _ _ => Nat.sub_le _ _

theorem ideal_prop_lem_14 (B : Type) [CommRing B] :
    (polynomialRingsDef_136 B).MvpolyPolyStruct42 (Ideal.span {X 0}) ∧
      (polynomialRingsDef_136 B).IsLinearRecurrenceLePred18 1 1 := by
  refine ⟨⟨rfl, fun _ => rfl, ?_⟩, fun j hj _ => Int.ofNat_le.mpr hj⟩
  change ∀ v : Fin 1 → MvPolynomial (Fin 1) B,
    (∃ u : Fin 1 → _, (Matrix.of fun _ _ : Fin 1 => X 0).mulVec u = v) ↔ ∀ k, v k ∈ _
  intro v
  simp only [funext_iff, Fin.forall_fin_one, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.of_apply, Ideal.mem_span_singleton]
  exact ⟨fun ⟨u, hu⟩ => ⟨u 0, hu.symm⟩, fun ⟨a, ha⟩ => ⟨fun _ => a, ha.symm⟩⟩

end ExplicitInequalities

end Arithmetic2.AbelianHeights
