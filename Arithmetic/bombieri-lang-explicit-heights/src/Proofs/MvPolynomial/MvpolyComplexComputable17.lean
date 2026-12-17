import Proofs.MvPolynomial.MvpolyRingHomComplexEq6

noncomputable section

namespace aux_sym_5167.AuxNs5782

open MvPolynomial V.aux_sym_956 V.aux_sym_7037 Computable

namespace AuxNs1326

abbrev aux_decl_639 : Type := ((ℕ × List AuxNs44) × List ℕ × List AuxNs44) × ℕ

abbrev aux_decl_874 : Type := List AuxNs5881 × List (List AuxNs44) × AuxNs44

def complexListDef_3 (N : ℕ) (T : List ℕ) (Q : List AuxNs44) (cs : List AuxNs5881) (aux_sym_744 : List (List AuxNs44)) (η : ℕ → ℂ) :
    Prop :=
  AuxNs141 N T Q η ∧ (∀ L ∈ aux_sym_744, ∃ U ∈ L, ¬ ev N U η = 0) ∧ ∀ c ∈ cs, ¬ c.AuxNs91 N T η

def complexListDef_2 (N : ℕ) (E : List AuxNs44) (T : List ℕ) (Q : List AuxNs44) (aux_sym_744 : List (List AuxNs44)) (x : ℕ → ℂ) : Prop :=
  auxDef_258 E x ∧ AuxNs141 N T Q x ∧ ∃ L ∈ aux_sym_744, ∀ U ∈ L, ev N U x = 0

def auxDef_12854 (σ : List ℕ × AuxNs5881 → ℕ) (y : aux_decl_639 × aux_decl_874) : Prop :=
  (∀ c ∈ y.2.1, σ (y.1.1.2.1, c) ≤ y.1.2) ∧ size y.2.2.2 ≤ y.1.2 ∧
  ¬ y.2.2.2.val (aux_sym_357 (List.range y.1.1.2.1.length) (X : ℕ → MvPolynomial ℕ ℤ)) = 0 ∧
  (∀ η, complexListDef_3 y.1.1.1.1 y.1.1.2.1 y.1.1.2.2 y.2.1 y.2.2.1 η → ¬ AuxNs4317 y.1.1.2.1 η) ∧
  ∀ x, ¬ (complexListDef_2 y.1.1.1.1 y.1.1.1.2 y.1.1.2.1 y.1.1.2.2 y.2.2.1 x ∧ ¬ y.2.2.2.val (aux_sym_357 y.1.1.2.1 x) = 0)


instance h_step_45905 : Primcodable AuxNs5881 := inferInstance

instance h_step_24410 : Primcodable aux_decl_874 := inferInstance

instance h_step_13384 : Primcodable (aux_decl_639 × aux_decl_874) := inferInstance

variable {α : Type} [Primcodable α]

lemma of_computable_lem_64 (hT : MatrixDetComputableStruct) {n : α → ℕ} {U : α → AuxNs44} (hn : Computable n) (hU : Computable U) :
    aux_sym_170 fun a x => ev (n a) (U a) x :=
  hT.val (c := U) (φ := fun (p : α × ℕ) x => aux_sym_357 (List.range (n p.1)) (fun i => x i) p.2) hU
    (hT.pick (T := fun a => List.range (n a)) (ψ := fun (p : α × ℕ) x => x p.2)
      (Primrec.list_range.to_comp.comp hn) (hT.var (f := fun p : α × ℕ => p.2) snd))

lemma of_computable_list_lem_5 (hT : MatrixDetComputableStruct) {T : α → List ℕ} {U : α → AuxNs44} (hT' : Computable T) (hU : Computable U) :
    aux_sym_170 fun a x => (U a).val (aux_sym_357 (T a) x) :=
  hT.val (c := U) (φ := fun (p : α × ℕ) x => aux_sym_357 (T p.1) (fun i => x i) p.2) hU
    (hT.pick (T := T) (ψ := fun (p : α × ℕ) x => x p.2) hT' (hT.var (f := fun p : α × ℕ => p.2) snd))

lemma eq_zero_of_complex_lem_114 (hT : MatrixDetComputableStruct) {φ : α → (ℕ → ℂ) → ℂ} (h : aux_sym_170 φ) :
    AuxNs125 fun a x => φ a x = 0 := by
  simpa using hT.eq h (hT.int (f := fun _ : α => (0 : ℤ)) (const 0))

lemma aux_lem_20698 (hD : RingHomComplexComputableStruct) (hV : listDef_83) :
    AuxNs344 fun (y : aux_decl_639 × aux_decl_874) η => AuxNs141 y.1.1.1.1 y.1.1.2.1 y.1.1.2.2 η :=
  hD.comp hV.2.1 (f := fun y : aux_decl_639 × aux_decl_874 => ((y.1.1.1.1, y.1.1.2.1), y.1.1.2.2))
    (v := fun p : (aux_decl_639 × aux_decl_874) × ℕ => p.2)
    (((fst.comp (fst.comp (fst.comp fst))).pair (fst.comp (snd.comp (fst.comp fst)))).pair
      (snd.comp (snd.comp (fst.comp fst)))) snd

lemma aux_lem_27794 (hD : RingHomComplexComputableStruct) (hT : MatrixDetComputableStruct) (hV : listDef_83) :
    AuxNs344 fun (y : aux_decl_639 × aux_decl_874) η => complexListDef_3 y.1.1.1.1 y.1.1.2.1 y.1.1.2.2 y.2.1 y.2.2.1 η := by
  have hN : Computable fun y : aux_decl_639 × aux_decl_874 => y.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have h_step_23329 : Computable fun y : aux_decl_639 × aux_decl_874 => y.1.1.2.1 := fst.comp (snd.comp (fst.comp fst))
  have hU : AuxNs344 fun (y : aux_decl_639 × aux_decl_874) η => ∀ L ∈ y.2.2.1, ∃ U ∈ L, ¬ ev y.1.1.1.1 U η = 0 :=
    hD.all (l := fun y : aux_decl_639 × aux_decl_874 => y.2.2.1) (hD.any (l := fun p : (aux_decl_639 × aux_decl_874) × List AuxNs44 => p.2)
      (eq_zero_of_complex_lem_114 hT (of_computable_lem_64 hT (n := fun q : ((aux_decl_639 × aux_decl_874) × List AuxNs44) × AuxNs44 => q.1.1.1.1.1.1)
        (U := fun q => q.2) (hN.comp (fst.comp fst)) snd)).2 snd) (fst.comp (snd.comp snd))
  have hc : AuxNs344 fun (y : aux_decl_639 × aux_decl_874) η => ∀ c ∈ y.2.1, ¬ c.AuxNs91 y.1.1.1.1 y.1.1.2.1 η :=
    hD.all (l := fun y : aux_decl_639 × aux_decl_874 => y.2.1) (hD.comp hV.1.2
      (f := fun p : (aux_decl_639 × aux_decl_874) × AuxNs5881 => ((p.1.1.1.1.1, p.1.1.1.2.1), p.2))
      (v := fun p : ((aux_decl_639 × aux_decl_874) × AuxNs5881) × ℕ => p.2) (((hN.comp fst).pair (h_step_23329.comp fst)).pair snd) snd)
      (fst.comp snd)
  exact hD.and (aux_lem_20698 hD hV) (hD.and hU hc)

lemma aux_lem_5623 (hD : RingHomComplexComputableStruct) (hT : MatrixDetComputableStruct) (hV : listDef_83) :
    AuxNs344 fun (y : aux_decl_639 × aux_decl_874) x => complexListDef_2 y.1.1.1.1 y.1.1.1.2 y.1.1.2.1 y.1.1.2.2 y.2.2.1 x := by
  have hN : Computable fun y : aux_decl_639 × aux_decl_874 => y.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have hS : AuxNs344 fun (y : aux_decl_639 × aux_decl_874) x => auxDef_258 y.1.1.1.2 x :=
    ⟨fun y => y.1.1.1.2, snd.comp (fst.comp (fst.comp fst)), fun _ _ => Iff.rfl⟩
  have hU : AuxNs344 fun (y : aux_decl_639 × aux_decl_874) x => ∃ L ∈ y.2.2.1, ∀ U ∈ L, ev y.1.1.1.1 U x = 0 :=
    hD.any (l := fun y : aux_decl_639 × aux_decl_874 => y.2.2.1) (hD.all (l := fun p : (aux_decl_639 × aux_decl_874) × List AuxNs44 => p.2)
      (eq_zero_of_complex_lem_114 hT (of_computable_lem_64 hT (n := fun q : ((aux_decl_639 × aux_decl_874) × List AuxNs44) × AuxNs44 => q.1.1.1.1.1.1)
        (U := fun q => q.2) (hN.comp (fst.comp fst)) snd)).1 snd) (fst.comp (snd.comp snd))
  exact hD.and hS (hD.and (aux_lem_20698 hD hV) hU)

lemma exists_of_computable_list_lem (hC : mvpolyCoeffMultisetDef) (h_step_41877 : MvpolyMatrixDetStruct3) (hD : RingHomComplexComputableStruct) (hT : MatrixDetComputableStruct) (hE : AuxNs1838)
    (h_step_7437 : complexComputableListDef) (hV : listDef_83) {σ : List ℕ × AuxNs5881 → ℕ} (hσ : Computable σ) :
    REPred fun z : aux_decl_639 => ∃ w : aux_decl_874, auxDef_12854 σ (z, w) := by
  have h_step_23329 : Computable fun y : aux_decl_639 × aux_decl_874 => y.1.1.2.1 := fst.comp (snd.comp (fst.comp fst))
  have hs : Computable fun y : aux_decl_639 × aux_decl_874 => y.1.2 := snd.comp fst
  have h_step_3241 : Computable fun y : aux_decl_639 × aux_decl_874 => y.2.2.2 := snd.comp (snd.comp snd)
  obtain ⟨_, hle⟩ := Primrec.nat_le
  obtain ⟨_, hlt⟩ := Primrec.nat_lt
  have h1 : REPred fun y : aux_decl_639 × aux_decl_874 => ∀ c ∈ y.2.1, σ (y.1.1.2.1, c) ≤ y.1.2 :=
    hE.all (l := fun y : aux_decl_639 × aux_decl_874 => y.2.1)
      (P := fun p : (aux_decl_639 × aux_decl_874) × AuxNs5881 => σ (p.1.1.1.2.1, p.2) ≤ p.1.1.2) (ComputablePred.to_re ⟨inferInstance,
      (hle.to_comp.comp ((hσ.comp ((h_step_23329.comp fst).pair snd)).pair (hs.comp fst))).of_eq
        fun _ => decide_eq_decide.2 Iff.rfl⟩) (fst.comp snd)
  have h2 : REPred fun y : aux_decl_639 × aux_decl_874 => size y.2.2.2 ≤ y.1.2 :=
    ComputablePred.to_re (p := fun y : aux_decl_639 × aux_decl_874 => size y.2.2.2 ≤ y.1.2) ⟨inferInstance, (hle.to_comp.comp ((h_step_41877.size.comp h_step_3241).pair hs)).of_eq
      fun _ => decide_eq_decide.2 Iff.rfl⟩
  have h_step_19259 : AuxNs4079 fun y : aux_decl_639 × aux_decl_874 =>
      y.2.2.2.val (aux_sym_357 (List.range y.1.1.2.1.length) (X : ℕ → MvPolynomial ℕ ℤ)) := by
    have hlt' : ComputablePred fun p : (aux_decl_639 × aux_decl_874) × ℕ => p.2 < p.1.1.1.2.1.length :=
      ⟨inferInstance, (hlt.to_comp.comp (snd.pair (list_length.comp (h_step_23329.comp fst)))).of_eq
        fun _ => decide_eq_decide.2 Iff.rfl⟩
    obtain ⟨c, hc, h_step_8070⟩ := h_step_41877.subst (p := fun y : aux_decl_639 × aux_decl_874 => y.2.2.2.val X) ⟨fun y => y.2.2.2, h_step_3241, fun _ => rfl⟩
      (h_step_41877.ite hlt' (h_step_41877.var (f := fun p : (aux_decl_639 × aux_decl_874) × ℕ => p.2) snd) (h_step_41877.int (f := fun _ => (0 : ℤ)) (const 0)))
    refine ⟨c, hc, fun y => (h_step_8070 y).trans ?_⟩
    have key := (hC y.2.2.2 []).2.2.2.2.2.1 (MvPolynomial ℕ ℤ) (aux_sym_357 (List.range y.1.1.2.1.length) X)
    dsimp only
    rw [key]
    congr 2
    funext i
    rw [list_lem_14]
    simp
  have h3 : REPred fun y : aux_decl_639 × aux_decl_874 =>
      ¬ y.2.2.2.val (aux_sym_357 (List.range y.1.1.2.1.length) (X : ℕ → MvPolynomial ℕ ℤ)) = 0 :=
    ComputablePred.to_re (h_step_41877.isZero h_step_19259).not
  have h4 := (h_step_7437 _ _ (aux_lem_27794 hD hT hV)).2 _ h_step_23329
  have h5 := (h_step_7437 _ _ (hD.and (aux_lem_5623 hD hT hV) (eq_zero_of_complex_lem_114 hT (of_computable_list_lem_5 hT h_step_23329 h_step_3241)).2)).1
  exact hE.ex (hE.and h1 (hE.and h2 (hE.and h3 (hE.and h4 h5))))

end AuxNs1326

end aux_sym_5167.AuxNs5782
