import Proofs.Measure.MeasureMvpolyTrace

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs6095
open aux_sym_4249 aux_sym_4249.aux_sym_3844 aux_sym_4249.AuxStruct26
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_sym_7328 aux_sym_5591 AuxStruct92 aux_sym_10603 aux_sym_8265)
open aux_sym_4249.AuxNs4096.aux_sym_9450 (aux_sym_384)

section Chain
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {κ : Type} [DecidableEq κ]

private theorem list_prod_le_of_finset_lem (V : Finset κ → M.Sub Unit) (f : κ → M.toAuxStruct26.subalgebraDef_25) (c : ℝ)
    (short : ∀ I β, β ∉ I → aux_sym_6360 (V I ⊓ Sub.linearMapComapDef_2 (f β) ⊥) ≤ c)
    (aux_sym_8187 : ∀ I β, β ∉ I → (V I).linearMapDef_4 (f β) ≤ V (insert β I)) :
    ∀ l : List κ, l.Nodup → ∀ I, (∀ β ∈ l, β ∉ I) →
      aux_sym_6360 (V I ⊓ Sub.linearMapComapDef_2 (l.map f).prod ⊥) ≤ l.length * c ∧
        (V I).linearMapDef_4 (l.map f).prod ≤ V (I ∪ l.toFinset)
  | [], _, I, _ => by
    have bot : Sub.linearMapComapDef_2 (1 : M.toAuxStruct26.subalgebraDef_25) (⊥ : M.Sub Unit) = ⊥ :=
      le_bot_iff.1 ((Sub.aux_eq_lem_13938 _).ge.trans ((Sub.aux_lem_23800 _).l_u_le _))
    simp [bot, aux_eq_zero_lem_1398, Sub.aux_eq_lem_13938]
  | β :: l, hl, I, hI => by
    obtain ⟨h_step_3434, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨ih₁, ih₂⟩ :=
      list_prod_le_of_finset_lem V f c short aux_sym_8187 l hl I fun β' h => hI β' (List.mem_cons_of_mem _ h)
    have hβ : β ∉ I ∪ l.toFinset := by
      simp only [Finset.mem_union, List.mem_toFinset, not_or]
      exact ⟨hI β List.mem_cons_self, h_step_3434⟩
    rw [List.map_cons, List.prod_cons]
    refine ⟨?_, ?_⟩
    · rw [aux_eq_lem_3533 (l.map f).prod, List.length_cons, Nat.cast_succ, add_one_mul, add_comm _ c]
      refine add_le_add ((aux_le_lem_1915 (le_inf ?_ ?_)).trans (short _ β hβ))
        ((aux_le_lem_1915 (inf_le_inf_right _ inf_le_left)).trans ih₁)
      · exact (Sub.aux_le_lem_3456 _ inf_le_left).trans ih₂
      · refine (Sub.aux_lem_23800 _).le_u ?_
        rw [← Sub.aux_eq_lem_2636]
        exact (Sub.aux_lem_23800 _).l_le inf_le_right
    · rw [Sub.aux_eq_lem_2636, List.toFinset_cons, Finset.union_insert]
      exact (Sub.aux_le_lem_3456 _ ih₂).trans (aux_sym_8187 _ β hβ)
end Chain

section Shift
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private theorem aux_eq_lem_16060 (Z : AuxStruct160 p dep) (β : aux_sym_384 dep) (k : ℕ) (t : aux_sym_384 dep → ℕ) :
    Z.ν β ^ k * Z.G.π t = Z.G.π (t + k • Pi.single β 1) * Z.ν β ^ k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, Z.aux_sym_8187, ← mul_assoc, ih, mul_assoc, succ_nsmul, add_assoc,
      add_comm (Pi.single β 1)]

private theorem le_of_finset_lem_80 (Z : AuxStruct160 p dep) (h : ℕ) (lo hi : ℝ)
    (I : Finset (aux_sym_384 dep)) (β : aux_sym_384 dep) (hβ : β ∉ I) :
    (Z.G.aux_sym_60 {t | ∀ β', auxDef_8919 p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈ Set.Ico lo hi}).linearMapDef_4
        (Z.ν β ^ (p ^ β.1.2 * h)) ≤
      Z.G.aux_sym_60 {t | ∀ β',
        auxDef_8919 p t β' - (if β' ∈ insert β I then (h : ℝ) else 0) ∈ Set.Ico lo hi} := by
  refine (Z.G.aux_le_lem_7076 (φ := fun t => t + (p ^ β.1.2 * h) • Pi.single β 1)
    (fun t => ?_) _).trans (Z.G.aux_le_lem_365 ?_)
  · rw [aux_eq_lem_16060, mul_assoc, aux_eq_lem_16060, ← mul_assoc, Z.G.idem]
  · rintro _ ⟨t, ht, rfl⟩ - β'
    have hp : ((p : ℝ) ^ β.1.2) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    rcases eq_or_ne β' β with rfl | aux_sym_8036
    · have e : auxDef_8919 p (t + (p ^ β'.1.2 * h) • Pi.single β' 1) β' = auxDef_8919 p t β' + h := by
        simp only [auxDef_8919, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        push_cast
        field_simp
      have h₀ : auxDef_8919 p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈ Set.Ico lo hi := ht β'
      simp only [hβ, ↓reduceIte, sub_zero] at h₀
      change auxDef_8919 p (t + (p ^ β'.1.2 * h) • Pi.single β' 1) β' - _ ∈ _
      simpa only [e, Finset.mem_insert_self, ↓reduceIte, add_sub_cancel_right] using h₀
    · have e : auxDef_8919 p (t + (p ^ β.1.2 * h) • Pi.single β 1) β' = auxDef_8919 p t β' := by
        simp [auxDef_8919, Pi.single_eq_of_ne aux_sym_8036]
      change auxDef_8919 p (t + (p ^ β.1.2 * h) • Pi.single β 1) β' - _ ∈ _
      simp only [e, Finset.mem_insert, aux_sym_8036, false_or]
      exact ht β'
end Shift

theorem aux_lem_27764 : AuxNs6531 := by
  intro _ box block p _ ι _ _ dep n a e σ S
  set P := aux_sym_161 (Fintype.card (aux_sym_384 dep)) n a e σ
  obtain ⟨v, aux_sym_6589, h_step_20144, h_step_23704, htail⟩ := box ι dep n a e σ P (fun l => (S.depth l).2) S.sizes rfl
  have hv₀ : 0 ≤ v := by
    refine le_trans ?_ aux_sym_6589
    have : 0 ≤ expCardProdDef dep n a e := by
      unfold expCardProdDef
      exact div_nonneg (Finset.prod_nonneg fun _ _ => by positivity) zero_le_two
    linarith
  set E := P.aux_sym_7723 ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ}
  have hE : MeasurableSet E := by
    have := P.measurable_lem_156 (B := aux_sym_384 dep)
    refine P.measurable_lem_13.inter ?_
    measurability
  have h_step_42253 : (aux_sym_8265 (aux_sym_10603 dep) (σ ^ 2)).real E ≤ aux_sym_6360 (S.Z.L.lift (S.X.C.cell E)) := by
    have aux_sym_6128 : E ∩ P.aux_sym_2331 = E :=
      Set.inter_eq_left.2 fun ω hω β => ⟨(hω.1.1 β).1, (hω.1.2 β).1⟩
    have h_step_26034 : E ∩ (P.aux_sym_2331 \ P.aux_sym_7723) = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 hω.1.1
    have cell : aux_sym_6360 (S.X.C.cell E) = (aux_sym_8265 (aux_sym_10603 dep) (σ ^ 2)).real E := by
      rw [← S.X.law]
      exact S.X.C.measurable_fld_7 E hE
    have len := (S.Z.L.length (S.X.C.cell E)).1
    rw [AuxStruct92.M, AuxStruct92.AuxNs187, ← S.X.C.measurable_fld_2 _ _ hE P.measurable_lem_72,
      ← S.X.C.measurable_fld_2 _ _ hE (P.measurable_lem_72.diff P.measurable_lem_13), aux_sym_6128, h_step_26034,
      S.X.C.aux_eq_lem_8136, aux_eq_zero_lem_1398, sub_zero, cell] at len
    linarith
  have aux_sym_7128 : v ≤ aux_sym_6360 (S.Z.box (P.Δ + 3) (2 * P.Δ + 3)) := by
    refine h_step_20144.trans (h_step_42253.trans (aux_le_lem_1915 ((S.Z.L.lift_le _ hE).trans (S.Z.G.aux_le_lem_365 ?_))))
    rintro t ⟨ω, ⟨⟨-, hω⟩, -⟩, hd⟩ - β
    have aux_sym_3679 := abs_le.1 (hd β)
    have h_step_38703 := hω β
    constructor <;> linarith
  let V : Finset (aux_sym_384 dep) → S.Z.N.Sub Unit := fun I => S.Z.G.aux_sym_60 {t | ∀ β',
    auxDef_8919 p t β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3)}
  let c := Real.exp (-(a - 1) ^ 2 / 4) * (3 * v) +
    (aux_sym_8265 (aux_sym_10603 dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} + 1 / (2 * σ)
  have short : ∀ I β, β ∉ I →
      aux_sym_6360 (V I ⊓ Sub.linearMapComapDef_2 (S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ⊥) ≤ c :=
    fun I β hβ => (block p ι dep n a e σ S I β hβ).trans
      (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (h_step_23704 I) (Real.exp_pos _).le) le_rfl) le_rfl)
  have chain := (list_prod_le_of_finset_lem V (fun β => S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) c short
    (fun I β hβ => le_of_finset_lem_80 S.Z.toAuxStruct160 _ _ _ I β hβ) _
    (Finset.nodup_toList Finset.univ) ∅ (by simp)).1
  have aux_sym_4068 : aux_sym_6360 (S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ⊓ S.Z.kernel ⌈P.N⌉₊) ≤
      Fintype.card (aux_sym_384 dep) * c := by
    have aux_sym_2596 : S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ≤ V ∅ := by
      refine S.Z.G.aux_le_lem_365 fun t ht _ β' => ?_
      simpa using ht β'
    refine (aux_le_lem_1915 (inf_le_inf_right _ aux_sym_2596)).trans (chain.trans_eq ?_)
    rw [Finset.length_toList, Finset.card_univ]
  have hx : Real.exp (-(a - 1) ^ 2 / 4) * (6 * Fintype.card (aux_sym_384 dep)) ≤ 1 := by
    calc Real.exp (-(a - 1) ^ 2 / 4) * (6 * Fintype.card (aux_sym_384 dep))
        ≤ Real.exp (-(a - 1) ^ 2 / 4) * Real.exp ((a - 1) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left S.sizes.tail.2 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hb : (0 : ℝ) ≤ Fintype.card (aux_sym_384 dep) := Nat.cast_nonneg _
  have h₁ : (Fintype.card (aux_sym_384 dep) : ℝ) * (Real.exp (-(a - 1) ^ 2 / 4) * (3 * v)) ≤ v / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hx hv₀]
  have h₂ : (Fintype.card (aux_sym_384 dep) : ℝ) *
      (aux_sym_8265 (aux_sym_10603 dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} ≤ Fintype.card (aux_sym_384 dep) * (1 / σ) :=
    mul_le_mul_of_nonneg_left htail hb
  have h₃ : (Fintype.card (aux_sym_384 dep) : ℝ) * c ≤
      v / 2 + 3 / 2 * (Fintype.card (aux_sym_384 dep) : ℝ) / σ := by
    have e₁ : (Fintype.card (aux_sym_384 dep) : ℝ) * (1 / σ) = Fintype.card (aux_sym_384 dep) / σ := by ring
    have e₂ : (Fintype.card (aux_sym_384 dep) : ℝ) * (1 / (2 * σ)) = Fintype.card (aux_sym_384 dep) / σ / 2 := by
      ring
    have e₃ : 3 / 2 * (Fintype.card (aux_sym_384 dep) : ℝ) / σ =
        3 / 2 * (Fintype.card (aux_sym_384 dep) / σ) := by ring
    simp only [c, mul_add]
    linarith
  linarith

end aux_sym_5167.AuxNs6095
