module
public import Proofs.MvPolynomial.MvpolyPolyRingHomNeZero2
public import Proofs.MvPolynomial.MvpolyMatrixDet143
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3
public import Proofs.General.AuxLemmas951

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389.AuxNs5524
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem aux_lt_lem_966 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b < G b :=
  calc b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem aux_lem_4245 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (h_step_50180 : AuxNs32.aux_sym_309 G)
    (E : AuxNs1828) {ι κ : Type} (W : ι → E.K) (m : ℕ) (hW : ∀ l, aux_sym_9536 (G m) E.y (W l))
    (a : κ → E.K) (ha : ∀ j, AuxNs6360 (aux_sym_7037.auxDef_9762 m) W (a j)) (j : κ) :
    aux_sym_9536 (G (G (aux_sym_7037.auxDef_9762 m))) E.y (a j) :=
  (h_step_50180 E (G (aux_sym_7037.auxDef_9762 m)) ι).1 W (a j) (fun l ↦ aux_sym_9536.mono (hG.1 (aux_sym_7037.aux_sym_901 m)) (hW l))
    (AuxNs6360.mono (aux_lt_lem_966 hG _).le (ha j))

theorem aux_lem_755 {G : ℕ → ℕ} (h_step_48755 : aux_sym_8606 G) (h_step_50180 : AuxNs32.aux_sym_309 G) (E : AuxNs1828)
    {ι κ : Type} (W : ι → E.K) (m : ℕ) (hW : ∀ l, aux_sym_9536 (G m) E.y (W l))
    (a : κ → E.K) (ha : ∀ j, AuxNs6360 (aux_sym_7037.auxDef_9762 m) W (a j)) (j : κ) :
    aux_sym_9536 (aux_sym_7037.auxDef_10692 G m) E.y (a j) :=
  aux_sym_9536.mono (h_step_48755.1 (aux_lt_lem_966 h_step_48755 _).le)
    (aux_lem_4245 h_step_48755 h_step_50180 E W m hW a ha j)

theorem mvpoly_aeval_ne_zero_of_intermediate_field_lem_10 {G : ℕ → ℕ} (h_step_48755 : aux_sym_8606 G) (h_step_50180 : AuxNs32.aux_sym_309 G)
    (h_step_29959 : AuxNs32.auxDef_230 G) (E : AuxNs1828) {ι κ : Type} [Fintype κ] (W : ι → E.K)
    (m : ℕ) (hτ : Fintype.card E.τ ≤ m) (hW : ∀ l, aux_sym_9536 (G m) E.y (W l))
    (hκ : Fintype.card κ ≤ aux_sym_7037.auxDef_9762 m) (a : κ → E.K)
    (ha : ∀ j, AuxNs6360 (aux_sym_7037.auxDef_9762 m) W (a j)) (y : E.K) (h_step_4077 : aux_sym_9536 (G m) E.y y)
    (hy : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range a)) y) :
    ∃ (L : ℕ) (A : Fin (L + 1) → MvPolynomial κ ℤ), L ≤ aux_sym_7037.auxDef_10692 G m ∧
      (∀ j, aux_sym_388 (aux_sym_7037.auxDef_10692 G m) (A j)) ∧
      aeval a (A (Fin.last L)) ≠ 0 ∧ ∑ j, aeval a (A j) * y ^ (j : ℕ) = 0 := by
  classical
  set g₂ := G (G (aux_sym_7037.auxDef_9762 m))
  have hf : aux_sym_7037.auxDef_9762 m < G (aux_sym_7037.auxDef_9762 m) := aux_lt_lem_966 h_step_48755 _
  have hf₂ : G (aux_sym_7037.auxDef_9762 m) < g₂ := aux_lt_lem_966 h_step_48755 _
  have aux_sym_6613 : m ≤ g₂ := (aux_sym_7037.aux_sym_901 m).trans (hf.trans hf₂).le
  have h_step_40784 : G m ≤ g₂ := (h_step_48755.1 (aux_sym_7037.aux_sym_901 m)).trans hf₂.le
  obtain ⟨s, hs⟩ := (AlgebraicIndependent.matroid ℚ E.K).exists_isBasis (Set.range a)
  obtain ⟨hind, hsub, -⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hs
  have h_step_42039 : IsAlgebraic (Algebra.adjoin ℚ s) y :=
    (AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis hs).mpr
      (IntermediateField.isAlgebraic_adjoin_iff.mp hy)
  choose e he using fun x : s ↦ hsub x.2
  have hae : a ∘ e = ((↑) : s → E.K) := funext he
  have h_step_43751 : Function.Injective e := fun x x' h ↦ Subtype.ext (by rw [← he x, ← he x', h])
  have : Fintype s := Fintype.ofInjective e h_step_43751
  have hcard : Fintype.card s ≤ Fintype.card κ := Fintype.card_le_of_injective e h_step_43751
  have h_step_5858 : AlgebraicIndependent ℚ ((↑) : s → E.K) := hind
  have h_step_32633 : ¬ AlgebraicIndependent ℚ (fun o : Option s ↦ o.elim y ((↑) : s → E.K)) := by
    rw [AlgebraicIndependent.option_iff, Subtype.range_coe]
    exact fun h ↦ h.2 h_step_42039
  have aux_sym_9871 : E.AuxStruct302 g₂ (fun o : Option s ↦ o.elim y ((↑) : s → E.K)) := by
    refine ⟨hτ.trans aux_sym_6613, ?_, ?_⟩
    · rw [Fintype.card_option]
      omega
    · rintro (_ | x)
      · exact aux_sym_9536.mono h_step_40784 h_step_4077
      · obtain ⟨j, hj⟩ := hsub x.2
        change aux_sym_9536 g₂ E.y (x : E.K)
        rw [← hj]
        exact aux_lem_4245 h_step_48755 h_step_50180 E W m hW a ha j
  obtain ⟨H, hH, h_step_53716, h_step_21811⟩ := h_step_29959 E g₂ (Option s) _ aux_sym_9871 h_step_32633
  obtain ⟨L, A, hL, hA, hlast, hsum⟩ :=
    mvpoly_coeff_ne_zero_of_option_lem _ h_step_5858 y H hH h_step_21811
  refine ⟨L, fun j ↦ rename e (A j), hL.trans h_step_53716.1, fun j ↦ ?_, ?_, ?_⟩
  · dsimp only
    rw [hA j]
    exact aux_sym_388.rename e (aux_sym_388.coeff_of_mvpoly_option_lem_3 h_step_53716 j)
  · rwa [aeval_rename, hae]
  · simpa only [aeval_rename, hae] using hsum

end AuxNs3019.AuxNs4389.AuxNs5524
