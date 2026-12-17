import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank22

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open MvPolynomial AuxNs6291

namespace MvpolyComplexNs17

def AuxNs5963 (n : ℕ) (C : AuxNs3853) (y : ℕ × ℕ → ℂ) : Prop :=
  (Irreducible (aux_sym_5331 n y) ∧ (aux_sym_5331 n y).totalDegree ≤ n) ∧ aeval C.z (aux_sym_5331 n y) = 0

theorem aux_eq_lem_5891 (pl : MvpolyComplexCoeffStruct) {G : MvPolynomial (Fin 2) ℂ} {n : ℕ} (h : G.totalDegree ≤ n) : ∃ y, aux_sym_5331 n y = G :=
  ⟨_, pl.aux_sym_1139 G n fun j => (degreeOf_le_totalDegree G j).trans h⟩

theorem aux_exists_lem_376 (pl : MvpolyComplexCoeffStruct) {n : ℕ} {C : AuxNs3853} (h : C.AuxNs6552 n) : ∃ y, AuxNs5963 n C y := by
  obtain ⟨G, h0, hd, hG⟩ := h
  obtain ⟨G', hi, h_step_37899, hG'⟩ := pl.aux_sym_4779 C G h0 hG
  have hd' : G'.totalDegree ≤ n := (totalDegree_le_of_dvd_of_isDomain h_step_37899 h0).trans hd
  obtain ⟨y, rfl⟩ := aux_eq_lem_5891 pl hd'
  exact ⟨y, ⟨hi, hd'⟩, hG'⟩

theorem AuxNs5963.aux_sym_377 {n : ℕ} {C : AuxNs3853} {y} (h : AuxNs5963 n C y) : C.AuxNs6552 n := ⟨_, h.1.1.ne_zero, h.1.2, h.2⟩

abbrev aux_sym_1549 (pl : MvpolyComplexCoeffStruct) (Γ : AuxStruct121) (n : Γ.P → ℕ) : AuxStruct121 :=
  Γ.ext (fun π _ => {C : AuxNs3853 // C.AuxNs6552 (n π)}) (fun _ => ℕ × ℕ) (fun π _ a y => AuxNs5963 (n π) a.1 y)
    fun _ _ a => aux_exists_lem_376 pl a.2

def swap (pl : MvpolyComplexCoeffStruct) (Γ : AuxStruct121) (n : Γ.P → ℕ) :
    Hom ((aux_sym_1549 pl Γ n).aux_sym_373 fun _ => Fin 2) (aux_sym_1549 pl (Γ.aux_sym_373 fun _ => Fin 2) n) :=
  ⟨fun p => p, AuxNs5212.id', fun x => ⟨(x.1.1, x.2), x.1.2⟩,
    fun _ => Sum.elim (Sum.elim (fun v => .inl (.inl v)) .inr) (fun w => .inl (.inr w)),
    fun _ _ _ hy => ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩⟩

theorem aux_decl_235 (dl : MvpolyComplexAevalStruct) (aux_sym_4070 : MvpolyMatrixDetStruct2) (pl : MvpolyComplexCoeffStruct) (Γ : AuxStruct121) {n : Γ.P → ℕ} (aux_sym_5630 : AuxNs5212 n) :
    AuxNs4528 (aux_sym_1549 pl Γ n) fun _ x => x.2.1 := by
  refine ⟨⟨n, aux_sym_5630, fun _ x => x.2.2⟩, ?_⟩
  have E := dl.complex_fld_10 (Γ := Γ.aux_sym_373 fun _ => Fin 2) (Y := fun π _ => {C : AuxNs3853 // C.AuxNs6552 (n π)})
    (W := fun _ => ℕ × ℕ) (r := fun π _ a y => AuxNs5963 (n π) a.1 y) (h := fun _ _ a => aux_exists_lem_376 pl a.2)
    (R := fun _ x a => a.1.aux_sym_7508 x.2) (R' := fun π x y => eval x.2 (aux_sym_5331 (n π) y) = 0) ?_ ?_
  · exact AuxNs111.pull E (swap pl Γ n)
  · exact aux_sym_4070.eq (pl.aux_sym_8752 (Γ := (Γ.aux_sym_373 fun _ => Fin 2).aux_sym_373 fun _ => ℕ × ℕ) aux_sym_5630 (dl.var _)
      ((dl.var (Γ := Γ) fun _ => Fin 2).pull (Hom.auxDef_9289 (Γ.aux_sym_373 fun _ => Fin 2) fun _ => ℕ × ℕ))) aux_sym_4070.zero
  · intro π x a y hr
    exact pl.on a.1 _ hr.1.1 hr.2 _

theorem aux_sym_1626 (dl : MvpolyComplexAevalStruct) (aux_sym_4070 : MvpolyMatrixDetStruct2) (pl : MvpolyComplexCoeffStruct) {G : MvPolynomial (Fin 2) ℂ} (hi : Irreducible G)
    {C C' : AuxNs3853} (h : aeval C.z G = 0) (h' : aeval C'.z G = 0) (Γ : AuxStruct121) (R) (hR : auxDef_1431 Γ R) (π x) :
    R π x C ↔ R π x C' := by
  obtain ⟨y, hy⟩ := aux_eq_lem_5891 pl (le_refl G.totalDegree)
  have N : AuxNs5963 G.totalDegree C y := by unfold AuxNs5963; rw [hy]; exact ⟨⟨hi, le_rfl⟩, h⟩
  have N' : AuxNs5963 G.totalDegree C' y := by unfold AuxNs5963; rw [hy]; exact ⟨⟨hi, le_rfl⟩, h'⟩
  obtain ⟨c, -, hc⟩ := hR (aux_sym_1549 pl Γ fun _ => G.totalDegree) (Hom.auxDef_13928 Γ _ _ _ _) _
    (aux_decl_235 dl aux_sym_4070 pl Γ (.const G.totalDegree))
  obtain ⟨R', -, hR'⟩ := hc π
  obtain ⟨aux_sym_3129, h0⟩ := Γ.ex π x
  exact (hR' ⟨x, ⟨C, N.aux_sym_377⟩⟩ (Sum.elim aux_sym_3129 y) ⟨h0, N⟩).trans (hR' ⟨x, ⟨C', N'.aux_sym_377⟩⟩ (Sum.elim aux_sym_3129 y) ⟨h0, N'⟩).symm

end MvpolyComplexNs17

open MvpolyComplexNs17

theorem aux_sym_5383 : auxDef_11795 := by
  intro dl aux_sym_4070 pl
  constructor
  · intro Γ R n aux_sym_5630 hR
    refine AuxNs111.congr (dl.fld_2082 (Γ := Γ) (Y := fun π _ => {C : AuxNs3853 // C.AuxNs6552 (n π)})
      (W := fun _ => ℕ × ℕ) (r := fun π _ a y => AuxNs5963 (n π) a.1 y) (h := fun _ _ a => aux_exists_lem_376 pl a.2)
      (R := fun π x a => R π x a.1) ?_ ?_)
      fun π x => ⟨fun ⟨C, hC, h⟩ => ⟨⟨C, hC⟩, h⟩, fun ⟨a, h⟩ => ⟨a.1, a.2, h⟩⟩
    · refine AuxNs111.congr (pl.fld_808 (Γ := Γ.aux_sym_373 fun _ => ℕ × ℕ) aux_sym_5630 (dl.var _))
        fun π x => ⟨fun ⟨_, h⟩ => h.1, fun h => ?_⟩
      obtain ⟨C, hC⟩ := pl.aux_sym_5632 _ h.1
      exact ⟨⟨C, AuxNs5963.aux_sym_377 ⟨h, hC⟩⟩, h, hC⟩
    · exact hR (aux_sym_1549 pl Γ n) (Hom.auxDef_13928 Γ _ _ _ _) _ (aux_decl_235 dl aux_sym_4070 pl Γ aux_sym_5630)
  · intro G h0
    let l := (UniqueFactorizationMonoid.factors G).toList
    have hl : ∀ i : Fin l.length, Irreducible (l.get i) := fun i =>
      UniqueFactorizationMonoid.irreducible_of_factor _ (Multiset.mem_toList.1 (List.get_mem l i))
    choose T hT using fun i => pl.aux_sym_5632 _ (hl i)
    refine ⟨l.length, T, fun C hC => ?_⟩
    obtain ⟨G', hi, h_step_37899, hG'⟩ := pl.aux_sym_4779 C G h0 hC
    obtain ⟨q, hq, ha⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd h0 hi h_step_37899
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 (Multiset.mem_toList.2 hq : q ∈ l)
    obtain ⟨u, hu⟩ := ha
    exact ⟨i, aux_sym_1626 dl aux_sym_4070 pl (hl i) (by rw [← hu, map_mul, hG', zero_mul]) (hT i)⟩
  · intro P _ n aux_sym_5630
    exact ⟨aux_sym_1549 pl (.aux_sym_363 P) n, Hom.auxDef_13928 _ _ _ _ _, _, aux_decl_235 dl aux_sym_4070 pl (.aux_sym_363 P) aux_sym_5630, fun π => π, AuxNs5212.id',
      fun _ => rfl, fun π C₀ h => ⟨⟨PUnit.unit, ⟨C₀, h⟩⟩, rfl⟩⟩

end aux_sym_5167.aux_sym_7037
