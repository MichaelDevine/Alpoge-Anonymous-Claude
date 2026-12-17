module
public import Proofs.General.AuxLemmas465
public import Proofs.MvPolynomial.MvpolyMatrixFinset5
public import Proofs.Derivation.DerivationKaehlerMvpoly5
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial AuxNs41

namespace AuxNs41.AuxNs5437

variable {ι B : Type} [CommRing B] (C : AuxNs5437 ι B)

structure MvpolyMatrixIdealStruct (𝔞 : Ideal (MvPolynomial ι B)) : Prop where
  rank_zero : C.rank 0 = 1
  fld_702 : ∀ k, C.twist 0 k = 0
  mvpoly_fld_2 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
    (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞

def auxDef_9551 (r t : ℕ) : Prop := ∀ j ≤ r, ∀ l, C.twist j l ≤ t

end AuxNs41.AuxNs5437

namespace AuxNs3439

def auxDef_4101 (t r : ℕ) : ℕ := t + 1 - r

def AuxNs3000 (n₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (B ι : Type) [CommRing B] [Fintype ι] [LinearOrder ι] (C : AuxNs5437 ι B)
    (𝔞 : Ideal (MvPolynomial ι B)) (t : ℕ) (d₀ : ℤ), C.MvpolyMatrixIdealStruct 𝔞 →
    (∀ j, j + 2 ≤ Fintype.card ι → C.matrixDef_97 j d₀) → C.auxDef_9551 (Fintype.card ι) t →
    (∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) →
    ∀ (B' ν : Type) [CommRing B'] [Algebra B B'] (q m : ℕ), n₀ t (Fintype.card ι) ≤ m →
      AuxNs5088 (mvpolyLinearMapIdealDef 𝔞 (ν →₀ B')) (mvpolySubmoduleLinearMapDef 𝔞 (ν →₀ B')) q m

theorem computable_lem_76 : Primrec₂ auxDef_4101 :=
  Primrec.nat_sub.comp (Primrec.succ.comp Primrec.fst) Primrec.snd

theorem computable_lem_356 : Computable₂ auxDef_4101 := computable_lem_76.to_comp

theorem AuxNs3000.mono {n₀ n₁ : ℕ → ℕ → ℕ} (h : AuxNs3000 n₀)
    (hn : ∀ t r, n₀ t r ≤ n₁ t r) : AuxNs3000 n₁ :=
  fun B ι _ _ _ C 𝔞 t d₀ hC hex h_step_50472 hloc B' ν _ _ q m hm =>
    h B ι C 𝔞 t d₀ hC hex h_step_50472 hloc B' ν q m ((hn _ _).trans hm)

section

variable {B ι : Type} [CommRing B] {C : AuxNs5437 ι B}

theorem aux_exists_lem_229 (C : AuxNs5437 ι B) (r : ℕ) : ∃ t, C.auxDef_9551 r t := by
  refine ⟨(Finset.range (r + 1)).sup fun j => Finset.univ.sup fun l => (C.twist j l).toNat,
    fun j hj l => (Int.self_le_toNat _).trans (Int.ofNat_le.mpr ?_)⟩
  exact (Finset.le_sup (f := fun l => (C.twist j l).toNat) (Finset.mem_univ l)).trans
    (Finset.le_sup (f := fun j => Finset.univ.sup fun l => (C.twist j l).toNat)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

theorem of_matrix_lem_102 {j : ℕ}
    (h : ∀ v, (C.diff j).mulVec v = 0 → ∃ u, (C.diff (j + 1)).mulVec u = v) (d₀ : ℤ) :
    C.matrixDef_97 j d₀ :=
  fun _ _ v _ aux_sym_6589 => h v aux_sym_6589

variable [Fintype ι] [LinearOrder ι] [Nonempty ι] {𝔞 : Ideal (MvPolynomial ι B)} {t : ℕ} {d₀ : ℤ}

theorem of_card_lem_82 (hex : ∀ j, j + 2 ≤ Fintype.card ι → C.matrixDef_97 j d₀)
    (h_step_50472 : C.auxDef_9551 (Fintype.card ι) t) {m : ℤ} (hm : t < m + Fintype.card ι) (n : ℕ) :
    C.finsetDef_41 0 n m := by
  rcases le_or_gt n (Fintype.card ι) with hn | hn
  · exact aux_lem_28760 ι B C n m d₀ hn (fun j hj => hex j (by omega))
      fun l => (h_step_50472 _ (Nat.sub_le _ _) l).trans_lt hm
  · exact of_card_lem_25 C n m hn

theorem of_ideal_localization_lem_7 (hC : C.MvpolyMatrixIdealStruct 𝔞)
    (hex : ∀ j, j + 2 ≤ Fintype.card ι → C.matrixDef_97 j d₀)
    (h_step_50472 : C.auxDef_9551 (Fintype.card ι) t)
    (hloc : ∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) {m : ℤ}
    (hm : t < m + Fintype.card ι) : Module.Flat B (C.aux_sym_6678 m) :=
  aux_lem_17087 aux_lem_1319 ι B C m
    (fun n _ => of_card_lem_82 hex h_step_50472 hm n)
    fun J aux_sym_5952 => aux_lem_16689 ι B C 𝔞 hC.fld_702 hC.mvpoly_fld_2 hloc J aux_sym_5952 m

theorem of_ideal_localization_lem_8 (hC : C.MvpolyMatrixIdealStruct 𝔞)
    (hex : ∀ j, j + 2 ≤ Fintype.card ι → C.matrixDef_97 j d₀)
    (h_step_50472 : C.auxDef_9551 (Fintype.card ι) t)
    (hloc : ∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c))))
    {R : Type} [CommRing R] (φ : B →+* R) (q : ℕ) {m : ℕ}
    (hm : auxDef_4101 t (Fintype.card ι) ≤ m) : AuxNs60.mvpolyLinearMapIdealDef_2 (𝔞.map (map φ)) q m := by
  let _ := φ.toAlgebra
  have hex' : ∀ j, j + 2 ≤ Fintype.card ι →
      (C.aux_sym_125 φ).matrixDef_97 j (max d₀ (t + 1 - Fintype.card ι)) := fun j hj =>
    aux_lem_33327 ι B R C _ (Fintype.card ι - 1)
      (fun i hi d hd => hex i (by omega) d ((le_max_left _ _).trans hd))
      (fun d hd => of_ideal_localization_lem_7 hC hex h_step_50472 hloc
        (by have := (le_max_right _ _).trans hd; omega)) j (by omega)
  exact aux_lem_1350 ι R (C.aux_sym_125 φ) (𝔞.map (map φ)) hC.rank_zero
    hC.fld_702 (aux_lem_26065 ι B R φ C 𝔞 hC.mvpoly_fld_2) q m
    (of_card_lem_82 hex' h_step_50472 (by unfold auxDef_4101 at hm; omega) q)

end

theorem aux_lem_25127 : AuxNs3000 auxDef_4101 := by
  intro B ι _ _ _ C 𝔞 t d₀ hC hex h_step_50472 hloc B' ν _ _ q m hm
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine aux_lem_13141 ι B B' ν 𝔞 q m ?_
    rw [Fintype.card_eq_zero, auxDef_4101] at hm
    omega
  exact aux_lem_16666 ι B B' ν 𝔞 q m
    (of_ideal_localization_lem_8 hC hex h_step_50472 hloc (algebraMap B B') q hm)

theorem aux_lem_25434 : AuxNs3000 fun t _ => t + 1 :=
  aux_lem_25127.mono fun _ _ => Nat.sub_le _ _

theorem ideal_lem_6 (B : Type) [CommRing B] :
    (matrixDef_39 B).MvpolyMatrixIdealStruct (Ideal.span {X 0}) ∧
      (matrixDef_39 B).auxDef_9551 1 1 := by
  refine ⟨⟨rfl, fun _ => rfl, ?_⟩, fun j hj _ => Int.ofNat_le.mpr hj⟩
  change ∀ v : Fin 1 → MvPolynomial (Fin 1) B,
    (∃ u : Fin 1 → _, (Matrix.of fun _ _ : Fin 1 => X 0).mulVec u = v) ↔ ∀ k, v k ∈ _
  intro v
  simp only [funext_iff, Fin.forall_fin_one, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.of_apply, Ideal.mem_span_singleton]
  exact ⟨fun ⟨u, hu⟩ => ⟨u 0, hu.symm⟩, fun ⟨a, ha⟩ => ⟨fun _ => a, ha.symm⟩⟩

end AuxNs3439

end aux_sym_5167.aux_sym_6953
