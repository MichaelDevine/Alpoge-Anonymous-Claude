module
public import Proofs.IntermediateField.IntermediateFieldPolyAlgHomLe
public import Proofs.WittVector.WittIntermediateFieldPolyLe
public import Proofs.WittVector.WittNumberFieldMvpoly30
public import Proofs.IntermediateField.IntermediateFieldPolyPrime2

@[expose] public section

noncomputable section

open aux_sym_4249 aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module aux_sym_5167.aux_sym_3096.AuxNs2295 aux_sym_5167.V.aux_sym_7037
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

theorem AuxNs4206.AuxNs5487.aux_lem_27962 {s : AuxNs1294} {ψ φ A : Type} [CommRing A] {t : AuxNs4206 s ψ φ A}
    {c : AuxNs4972 s ψ φ} {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ} (h : t.AuxNs5487 c) (hT : AuxStruct81)
    (hs : s.AuxNs5898 (G^[i] b)) (hc : c.AuxNs5898 (G^[i] b)) (aux_sym_8921 : t.AuxNs5898 (auxDef_12916 A) (G^[i] b)) :
    AuxNs1206 (G^[i + 60] b) (t.aux_sym_69 c) (t.aux_sym_199 c) := by
  classical
  have hP : ∀ f, ∃ k ≤ G^[i + 50] b, ∀ (p : ℕ) [Fact p.Prime] (j j' : auxDef_13761 s.σ.g) (m : ℕ),
      j.1.1 * m + j'.1.1 = p + 1 → ∃ r ∈ submoduleDef_114 p ((t.pair f).aux_sym_69 t.base (c.first f) c.power) (k * p),
        ∀ (x : AuxNs2342 p A) (C : AuxNs4184 t.base x), C.auxDef_4657 j j' m = r x := fun f =>
    (h.pair f).prime_le_lem_2 hG c.power_pos hc.power hs aux_sym_8921.base (aux_sym_8921.pair f)
  choose aux_sym_1615 h_step_16784 aux_sym_10693 using hP
  obtain ⟨aux_sym_1691, h_step_53721, h_step_33949⟩ := h.prime_le_lem_11 hG hT hs hc aux_sym_8921
  have hg := s.σ.two_le
  have h_step_13652 : s.σ.auxDef_1669 ≤ G^[i + 60] b := hG.up (hs.model.aux_le_lem_3215 hG) (by omega)
  have h_step_21385 : 4 * (8 * s.σ.g - 8) + 2 ≤ G^[i + 60] b := by
    have e1 : 4 * (8 * s.σ.g - 8) ≤ G^[i + 4] b :=
      hG.aux_sym_351 (hG.aux_le_lem_107 (i := i + 1) (by norm_num)) (aux_le_lem_5056 hG hs.model.aux_sym_2928)
    have e2 : 2 ≤ G^[i + 4] b := hG.aux_le_lem_107 (i := i + 2) (by norm_num)
    exact hG.up (hG.aux_sym_266 e1 e2) (by omega)
  have h_step_2236 : aux_sym_1691 ≤ G^[i + 60] b := hG.up h_step_53721 (by omega)
  have hKP : ∀ f, aux_sym_1615 f + 1 ≤ G^[i + 60] b := fun f => hG.up (hG.aux_le_lem_105 (h_step_16784 f)) (by omega)
  intro p _ hp x₀
  have hpd : s.σ.auxDef_1669 < p := lt_of_le_of_lt h_step_13652 hp
  have hpn : 4 * (8 * s.σ.g - 8) + 2 < p := lt_of_le_of_lt h_step_21385 hp
  have hpT : aux_sym_1691 < p := lt_of_le_of_lt h_step_2236 hp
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
      calc p * 1 + aux_sym_1615 f * p = (aux_sym_1615 f + 1) * p := by ring
        _ ≤ G^[i + 60] b * p := Nat.mul_le_mul_right          p (hKP f)
    · rw [show t.aux_sym_199 c (.inl f) = t.base.aux_sym_7085 from rfl, ← mul_assoc, ← mul_pow, ← map_mul,
        mul_comm t.base.aux_sym_7085 t.base.U, h.base.fld_1939, map_one, one_pow, one_mul]
      funext x
      exact hrx x (C x)
  · obtain ⟨r, hr, hrx⟩ := h_step_33949 p hpT f ⟨w, a⟩ m (show 4 * (8 * s.σ.g - 8) < j by omega) h2 C
    exact ⟨r, aux_lem_8859 subset_rfl (Nat.mul_le_mul_right p h_step_2236) hr, hrx⟩

end aux_sym_5167.aux_sym_3096
