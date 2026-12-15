import Proofs.PolynomialRings.SearchHeightsArtinGaloisEq

noncomputable section

namespace Arithmetic2.SearchHeights

open MvPolynomial V.SchemeSetting V.EffectiveForm Computable

namespace PolynomialRingsNs416

abbrev CoreArithmeticStruct168 : Type := ((ℕ × List SearchProcedure) × List ℕ × List SearchProcedure) × ℕ

abbrev LinearRecurrenceStruct24 : Type := List ArtinGaloisNs2698 × List (List SearchProcedure) × SearchProcedure

def IsLinearRecurrencePropPred2 (N : ℕ) (T : List ℕ) (Q : List SearchProcedure) (cs : List ArtinGaloisNs2698) (IsComplexAnalyticMemPred2 : List (List SearchProcedure)) (η : ℕ → ℂ) :
    Prop :=
  ArtinGaloisNs14 N T Q η ∧ (∀ L ∈ IsComplexAnalyticMemPred2, ∃ U ∈ L, ¬ ev N U η = 0) ∧ ∀ c ∈ cs, ¬ c.CoreArithmeticModelNs N T η

def IsLinearRecurrenceExistsPred12 (N : ℕ) (E : List SearchProcedure) (T : List ℕ) (Q : List SearchProcedure) (IsComplexAnalyticMemPred2 : List (List SearchProcedure)) (x : ℕ → ℂ) : Prop :=
  IsLinearRecurrenceExistsPred2 E x ∧ ArtinGaloisNs14 N T Q x ∧ ∃ L ∈ IsComplexAnalyticMemPred2, ∀ U ∈ L, ev N U x = 0

def IsMvpolyPolyIdealExistsPred180 (σ : List ℕ × ArtinGaloisNs2698 → ℕ) (y : CoreArithmeticStruct168 × LinearRecurrenceStruct24) : Prop :=
  (∀ c ∈ y.2.1, σ (y.1.1.2.1, c) ≤ y.1.2) ∧ size y.2.2.2 ≤ y.1.2 ∧
  ¬ y.2.2.2.val (IsCoreArithmeticExistsPred22 (List.range y.1.1.2.1.length) (X : ℕ → MvPolynomial ℕ ℤ)) = 0 ∧
  (∀ η, IsLinearRecurrencePropPred2 y.1.1.1.1 y.1.1.2.1 y.1.1.2.2 y.2.1 y.2.2.1 η → ¬ ArtinGaloisNs1996 y.1.1.2.1 η) ∧
  ∀ x, ¬ (IsLinearRecurrenceExistsPred12 y.1.1.1.1 y.1.1.1.2 y.1.1.2.1 y.1.1.2.2 y.2.2.1 x ∧ ¬ y.2.2.2.val (IsCoreArithmeticExistsPred22 y.1.1.2.1 x) = 0)


instance h_step_hyp_51842 : Primcodable ArtinGaloisNs2698 := inferInstance

instance h_step_hyp_27594 : Primcodable LinearRecurrenceStruct24 := inferInstance

instance h_step_hyp_15154 : Primcodable (CoreArithmeticStruct168 × LinearRecurrenceStruct24) := inferInstance

variable {α : Type} [Primcodable α]

lemma linear_recurrence_eq_of_computable_lem_48 (hT : ComputableComputableStruct) {n : α → ℕ} {U : α → SearchProcedure} (hn : Computable n) (hU : Computable U) :
    LinearRecurrenceNs8 fun a x => ev (n a) (U a) x :=
  hT.val (c := U) (φ := fun (p : α × ℕ) x => IsCoreArithmeticExistsPred22 (List.range (n p.1)) (fun i => x i) p.2) hU
    (hT.pick (T := fun a => List.range (n a)) (ψ := fun (p : α × ℕ) x => x p.2)
      (Primrec.list_range.to_comp.comp hn) (hT.var (f := fun p : α × ℕ => p.2) snd))

lemma linear_recurrence_eq_of_computable_lem_46 (hT : ComputableComputableStruct) {T : α → List ℕ} {U : α → SearchProcedure} (hT' : Computable T) (hU : Computable U) :
    LinearRecurrenceNs8 fun a x => (U a).val (IsCoreArithmeticExistsPred22 (T a) x) :=
  hT.val (c := U) (φ := fun (p : α × ℕ) x => IsCoreArithmeticExistsPred22 (T p.1) (fun i => x i) p.2) hU
    (hT.pick (T := T) (ψ := fun (p : α × ℕ) x => x p.2) hT' (hT.var (f := fun p : α × ℕ => p.2) snd))

lemma linear_recurrence_eq_zero_lem_54 (hT : ComputableComputableStruct) {φ : α → (ℕ → ℂ) → ℂ} (h : LinearRecurrenceNs8 φ) :
    SchemesCurvesNs14 fun a x => φ a x = 0 := by
  simpa using hT.eq h (hT.int (f := fun _ : α => (0 : ℤ)) (const 0))

lemma linear_recurrence_eq_lem_628 (hD : ComputableStruct8) (hV : IsPolynomialRingsEqPred1444) :
    LinearRecurrenceNs10 fun (y : CoreArithmeticStruct168 × LinearRecurrenceStruct24) η => ArtinGaloisNs14 y.1.1.1.1 y.1.1.2.1 y.1.1.2.2 η :=
  hD.comp hV.2.1 (f := fun y : CoreArithmeticStruct168 × LinearRecurrenceStruct24 => ((y.1.1.1.1, y.1.1.2.1), y.1.1.2.2))
    (v := fun p : (CoreArithmeticStruct168 × LinearRecurrenceStruct24) × ℕ => p.2)
    (((fst.comp (fst.comp (fst.comp fst))).pair (fst.comp (snd.comp (fst.comp fst)))).pair
      (snd.comp (snd.comp (fst.comp fst)))) snd

lemma linear_recurrence_eq_lem_848 (hD : ComputableStruct8) (hT : ComputableComputableStruct) (hV : IsPolynomialRingsEqPred1444) :
    LinearRecurrenceNs10 fun (y : CoreArithmeticStruct168 × LinearRecurrenceStruct24) η => IsLinearRecurrencePropPred2 y.1.1.1.1 y.1.1.2.1 y.1.1.2.2 y.2.1 y.2.2.1 η := by
  have hN : Computable fun y : CoreArithmeticStruct168 × LinearRecurrenceStruct24 => y.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have h_step_hyp_26376 : Computable fun y : CoreArithmeticStruct168 × LinearRecurrenceStruct24 => y.1.1.2.1 := fst.comp (snd.comp (fst.comp fst))
  have hU : LinearRecurrenceNs10 fun (y : CoreArithmeticStruct168 × LinearRecurrenceStruct24) η => ∀ L ∈ y.2.2.1, ∃ U ∈ L, ¬ ev y.1.1.1.1 U η = 0 :=
    hD.all (l := fun y : CoreArithmeticStruct168 × LinearRecurrenceStruct24 => y.2.2.1) (hD.any (l := fun p : (CoreArithmeticStruct168 × LinearRecurrenceStruct24) × List SearchProcedure => p.2)
      (linear_recurrence_eq_zero_lem_54 hT (linear_recurrence_eq_of_computable_lem_48 hT (n := fun q : ((CoreArithmeticStruct168 × LinearRecurrenceStruct24) × List SearchProcedure) × SearchProcedure => q.1.1.1.1.1.1)
        (U := fun q => q.2) (hN.comp (fst.comp fst)) snd)).2 snd) (fst.comp (snd.comp snd))
  have hc : LinearRecurrenceNs10 fun (y : CoreArithmeticStruct168 × LinearRecurrenceStruct24) η => ∀ c ∈ y.2.1, ¬ c.CoreArithmeticModelNs y.1.1.1.1 y.1.1.2.1 η :=
    hD.all (l := fun y : CoreArithmeticStruct168 × LinearRecurrenceStruct24 => y.2.1) (hD.comp hV.1.2
      (f := fun p : (CoreArithmeticStruct168 × LinearRecurrenceStruct24) × ArtinGaloisNs2698 => ((p.1.1.1.1.1, p.1.1.1.2.1), p.2))
      (v := fun p : ((CoreArithmeticStruct168 × LinearRecurrenceStruct24) × ArtinGaloisNs2698) × ℕ => p.2) (((hN.comp fst).pair (h_step_hyp_26376.comp fst)).pair snd) snd)
      (fst.comp snd)
  exact hD.and (linear_recurrence_eq_lem_628 hD hV) (hD.and hU hc)

lemma linear_recurrence_eq_lem_160 (hD : ComputableStruct8) (hT : ComputableComputableStruct) (hV : IsPolynomialRingsEqPred1444) :
    LinearRecurrenceNs10 fun (y : CoreArithmeticStruct168 × LinearRecurrenceStruct24) x => IsLinearRecurrenceExistsPred12 y.1.1.1.1 y.1.1.1.2 y.1.1.2.1 y.1.1.2.2 y.2.2.1 x := by
  have hN : Computable fun y : CoreArithmeticStruct168 × LinearRecurrenceStruct24 => y.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have hS : LinearRecurrenceNs10 fun (y : CoreArithmeticStruct168 × LinearRecurrenceStruct24) x => IsLinearRecurrenceExistsPred2 y.1.1.1.2 x :=
    ⟨fun y => y.1.1.1.2, snd.comp (fst.comp (fst.comp fst)), fun _ _ => Iff.rfl⟩
  have hU : LinearRecurrenceNs10 fun (y : CoreArithmeticStruct168 × LinearRecurrenceStruct24) x => ∃ L ∈ y.2.2.1, ∀ U ∈ L, ev y.1.1.1.1 U x = 0 :=
    hD.any (l := fun y : CoreArithmeticStruct168 × LinearRecurrenceStruct24 => y.2.2.1) (hD.all (l := fun p : (CoreArithmeticStruct168 × LinearRecurrenceStruct24) × List SearchProcedure => p.2)
      (linear_recurrence_eq_zero_lem_54 hT (linear_recurrence_eq_of_computable_lem_48 hT (n := fun q : ((CoreArithmeticStruct168 × LinearRecurrenceStruct24) × List SearchProcedure) × SearchProcedure => q.1.1.1.1.1.1)
        (U := fun q => q.2) (hN.comp (fst.comp fst)) snd)).1 snd) (fst.comp (snd.comp snd))
  exact hD.and hS (hD.and (linear_recurrence_eq_lem_628 hD hV) hU)

lemma linear_recurrence_prop_of_computable_lem (hC : IsMvpolyPolyDerivIffPred) (h_eq_hyp_7304 : MvpolyPolyStruct146) (hD : ComputableStruct8) (hT : ComputableComputableStruct) (hE : LinearRecurrenceNs44)
    (h_le_hyp_2016 : ComputableStruct2) (hV : IsPolynomialRingsEqPred1444) {σ : List ℕ × ArtinGaloisNs2698 → ℕ} (hσ : Computable σ) :
    REPred fun z : CoreArithmeticStruct168 => ∃ w : LinearRecurrenceStruct24, IsMvpolyPolyIdealExistsPred180 σ (z, w) := by
  have h_step_hyp_26376 : Computable fun y : CoreArithmeticStruct168 × LinearRecurrenceStruct24 => y.1.1.2.1 := fst.comp (snd.comp (fst.comp fst))
  have hs : Computable fun y : CoreArithmeticStruct168 × LinearRecurrenceStruct24 => y.1.2 := snd.comp fst
  have h_step_hyp_3686 : Computable fun y : CoreArithmeticStruct168 × LinearRecurrenceStruct24 => y.2.2.2 := snd.comp (snd.comp snd)
  obtain ⟨_, hle⟩ := Primrec.nat_le
  obtain ⟨_, hlt⟩ := Primrec.nat_lt
  have h1 : REPred fun y : CoreArithmeticStruct168 × LinearRecurrenceStruct24 => ∀ c ∈ y.2.1, σ (y.1.1.2.1, c) ≤ y.1.2 :=
    hE.all (l := fun y : CoreArithmeticStruct168 × LinearRecurrenceStruct24 => y.2.1)
      (P := fun p : (CoreArithmeticStruct168 × LinearRecurrenceStruct24) × ArtinGaloisNs2698 => σ (p.1.1.1.2.1, p.2) ≤ p.1.1.2) (ComputablePred.to_re ⟨inferInstance,
      (hle.to_comp.comp ((hσ.comp ((h_step_hyp_26376.comp fst).pair snd)).pair (hs.comp fst))).of_eq
        fun _ => decide_eq_decide.2 Iff.rfl⟩) (fst.comp snd)
  have h2 : REPred fun y : CoreArithmeticStruct168 × LinearRecurrenceStruct24 => size y.2.2.2 ≤ y.1.2 :=
    ComputablePred.to_re (p := fun y : CoreArithmeticStruct168 × LinearRecurrenceStruct24 => size y.2.2.2 ≤ y.1.2) ⟨inferInstance, (hle.to_comp.comp ((h_eq_hyp_7304.size.comp h_step_hyp_3686).pair hs)).of_eq
      fun _ => decide_eq_decide.2 Iff.rfl⟩
  have h_step_hyp_21764 : LinearRecurrenceNatNs6 fun y : CoreArithmeticStruct168 × LinearRecurrenceStruct24 =>
      y.2.2.2.val (IsCoreArithmeticExistsPred22 (List.range y.1.1.2.1.length) (X : ℕ → MvPolynomial ℕ ℤ)) := by
    have hlt' : ComputablePred fun p : (CoreArithmeticStruct168 × LinearRecurrenceStruct24) × ℕ => p.2 < p.1.1.1.2.1.length :=
      ⟨inferInstance, (hlt.to_comp.comp (snd.pair (list_length.comp (h_step_hyp_26376.comp fst)))).of_eq
        fun _ => decide_eq_decide.2 Iff.rfl⟩
    obtain ⟨c, hc, h_exp_le_hyp_16⟩ := h_eq_hyp_7304.subst (p := fun y : CoreArithmeticStruct168 × LinearRecurrenceStruct24 => y.2.2.2.val X) ⟨fun y => y.2.2.2, h_step_hyp_3686, fun _ => rfl⟩
      (h_eq_hyp_7304.ite hlt' (h_eq_hyp_7304.var (f := fun p : (CoreArithmeticStruct168 × LinearRecurrenceStruct24) × ℕ => p.2) snd) (h_eq_hyp_7304.int (f := fun _ => (0 : ℤ)) (const 0)))
    refine ⟨c, hc, fun y => (h_exp_le_hyp_16 y).trans ?_⟩
    have key := (hC y.2.2.2 []).2.2.2.2.2.1 (MvPolynomial ℕ ℤ) (IsCoreArithmeticExistsPred22 (List.range y.1.1.2.1.length) X)
    dsimp only
    rw [key]
    congr 2
    funext i
    rw [polynomial_rings_lt_lem_208]
    simp
  have h3 : REPred fun y : CoreArithmeticStruct168 × LinearRecurrenceStruct24 =>
      ¬ y.2.2.2.val (IsCoreArithmeticExistsPred22 (List.range y.1.1.2.1.length) (X : ℕ → MvPolynomial ℕ ℤ)) = 0 :=
    ComputablePred.to_re (h_eq_hyp_7304.isZero h_step_hyp_21764).not
  have h4 := (h_le_hyp_2016 _ _ (linear_recurrence_eq_lem_848 hD hT hV)).2 _ h_step_hyp_26376
  have h5 := (h_le_hyp_2016 _ _ (hD.and (linear_recurrence_eq_lem_160 hD hT hV) (linear_recurrence_eq_zero_lem_54 hT (linear_recurrence_eq_of_computable_lem_46 hT h_step_hyp_26376 h_step_hyp_3686)).2)).1
  exact hE.ex (hE.and h1 (hE.and h2 (hE.and h3 (hE.and h4 h5))))

end PolynomialRingsNs416

end Arithmetic2.SearchHeights
