module
public import Proofs.WittVector.WittIntermediateFieldPolyMem
public import Proofs.WittVector.WittIntermediateFieldPoly2

@[expose] public section

noncomputable section

open aux_sym_4249 aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module aux_sym_5167.aux_sym_3096.AuxNs2295
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

theorem AuxNs4206.AuxNs5487.aux_lem_30547 {s : AuxNs1294} {ψ φ A : Type} [Finite ψ] [Finite φ] [CommRing A]
    {t : AuxNs4206 s ψ φ A} {c : AuxNs4972 s ψ φ} (h : t.AuxNs5487 c) (hT : AuxStruct81) :
    primeDef_55 (t.aux_sym_69 c) (t.aux_sym_199 c) := by
  classical
  have hP : ∀ f, ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (i j : auxDef_13761 s.σ.g) (m : ℕ), i.1.1 * m + j.1.1 = p + 1 →
      ∃ r ∈ submoduleDef_114 p ((t.pair f).aux_sym_69 t.base (c.first f) c.power) (k * p), ∀ (x : AuxNs2342 p A)
        (C : AuxNs4184 t.base x), C.auxDef_4657 i j m = r x := fun f => (h.pair f).aux_sym_3218 c.power_pos
  choose aux_sym_1615 aux_sym_10693 using hP
  obtain ⟨aux_sym_1691, h_step_33949⟩ := h.prime_lt_lem_2 hT
  let _ : Fintype ψ := Fintype.ofFinite ψ
  have hg := s.σ.two_le
  refine ⟨max s.σ.auxDef_1669 (max (4 * (8 * s.σ.g - 8) + 2) (max aux_sym_1691 (Finset.univ.sup aux_sym_1615 + 1))), ?_⟩
  intro p _ hp x₀
  have hpd : s.σ.auxDef_1669 < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hpn : 4 * (8 * s.σ.g - 8) + 2 < p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hp
  have hpT : aux_sym_1691 < p := lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hp
  have hpP : Finset.univ.sup aux_sym_1615 + 1 < p :=
    lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hp
  set K := max s.σ.auxDef_1669 (max (4 * (8 * s.σ.g - 8) + 2) (max aux_sym_1691 (Finset.univ.sup aux_sym_1615 + 1))) with hK
  obtain ⟨m, j, h1, h2, h3, h4⟩ :=
    aux_le_lem_5537 (n := 4 * (8 * s.σ.g - 8)) (p := p) (by omega) (by omega)
  let w : AuxNs175 s.σ.g := ⟨j, by simp only [Finset.mem_Icc]; omega⟩
  let C : ∀ x : AuxNs2342 p A, AuxNs4184 t.base x := fun x => Classical.choice (h.base.aux_nonempty_lem_34 hpd x)
  obtain ⟨a, ha⟩ := (C x₀).aux_ne_zero_lem_561 h.base c.auxDef_4502 w (m := m) h1 h2
  refine ⟨fun x => (C x).auxDef_4657 c.auxDef_4502 ⟨w, a⟩ m, ha, ?_⟩
  rintro (f | f)
  · obtain ⟨r, hr, hrx⟩ := aux_sym_10693 f p c.auxDef_4502 ⟨w, a⟩ m h2
    refine ⟨aux_decl_236 p t.base.U ^ p * r, ?_, ?_⟩
    · have hU : t.base.U ∈ t.aux_sym_69 c (.inl f) := Set.mem_insert _ _
      have hmem := aux_mem_lem_1003 (aux_lem_4412 (aux_mem_lem_2674 (p := p) hU) p) hr
      refine aux_lem_8859 subset_rfl ?_ hmem
      have hf : aux_sym_1615 f ≤ Finset.univ.sup aux_sym_1615 := Finset.le_sup (Finset.mem_univ f)
      have hk : aux_sym_1615 f + 1 ≤ K := by
        rw [hK]
        exact (Nat.add_le_add_right hf 1).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      calc p * 1 + aux_sym_1615 f * p = (aux_sym_1615 f + 1) * p := by ring
        _ ≤ K * p := Nat.mul_le_mul_right p hk
    · rw [show t.aux_sym_199 c (.inl f) = t.base.aux_sym_7085 from rfl, ← mul_assoc, ← mul_pow, ← map_mul,
        mul_comm t.base.aux_sym_7085 t.base.U, h.base.fld_1939, map_one, one_pow, one_mul]
      funext x
      exact hrx x (C x)
  · obtain ⟨r, hr, hrx⟩ := h_step_33949 p hpT f ⟨w, a⟩ m (show 4 * (8 * s.σ.g - 8) < j by omega) h2 C
    have hk : aux_sym_1691 ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact ⟨r, aux_lem_8859 subset_rfl (Nat.mul_le_mul_right p hk) hr, hrx⟩

end aux_sym_5167.aux_sym_3096
