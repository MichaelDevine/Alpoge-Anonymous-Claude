import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem aux_lem_9026 : auxDef_7768 := by
  intro T hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM β hn
  have hC := T.aux_sym_6199.aux_sym_5632
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have co := T.loc.coord L Ω F t₀ hB X b S M hM
  have sp := (T.loc.split L Ω F t₀ hB X b S M hM β).2
  obtain ⟨-, -, -, aux_sym_4350, aux_sym_725, -⟩ := hI L Ω F t₀ hB X b S M hM β
  have := hB.char
  have := AuxNs699.fld_2218 (k := Ω) (F := F)
  have aux_sym_6691 : b.1 2⁻¹ = 1 := by simpa [map_ofNat] using b.aux_eq_lem_84 (inv_ne_zero (two_ne_zero' L))
  obtain ⟨c, c0, c1, c2⟩ := (hM.par β).2.2 hn
  have aux_sym_10146 := congrArg (M.v (S.aux_sym_2786 β).1) c2
  rw [map_mul, (co _).2.2.1, mul_one, hM.ext] at aux_sym_10146
  obtain ⟨ξ, rfl⟩ := hB.aux_lem_159 c two_pos
  have h_step_55555 : ξ ≠ 0 := fun h => c0 (by simp [h])
  have h_step_22741 : b.1 ξ < 1 := by
    rw [map_pow] at c1
    exact lt_of_pow_lt_pow_left₀ 2 zero_le (by rwa [one_pow])
  have x1 : M.par β ∈ M.ring hC β := (hM.par β).1
  have aux_sym_2778 : M.par (S.aux_sym_2786 β) ∈ M.ring hC β := by
    have := (hM.par (S.aux_sym_2786 β)).1
    rwa [M.aux_lem_29337] at this
  have pt : ∀ ζ, ζ ^ 2 = ξ ^ 2 → b.1 ζ = b.1 ξ → ∃ l : F →ₗ[Ω] Ω, l 1 = 1 ∧ ∀ a ∈ M.ring hC β,
      b.1 (l a - algebraMap L Ω (M.ev β a)) < 1 ∧ ∀ a' ∈ M.ring hC β,
        l (M.par β * a + M.par (S.aux_sym_2786 β) * a') = ζ * l (a + a') := fun ζ aux_sym_7014 aux_sym_619 => by
    obtain ⟨p, ⟨p1, p2⟩, -⟩ := (co β).2.1 ζ ⟨aux_sym_619 ▸ h_step_22741, fun _ => by
      rw [aux_sym_10146, aux_sym_619, map_pow, sq]
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr h_step_55555)) h_step_22741⟩
    let U : Submodule Ω F := ⟨⟨⟨{a | p.aux_decl_218 0 a}, hC.aux_sym_3120 Ω F p 0 _ _⟩, .inl rfl⟩, fun e a h => by
      simpa [Algebra.smul_def] using p.aux_sym_1014 hC.aux_sym_7194 (p.aux_sym_1816 hC.fld_124 e) h⟩
    have va := fun {a a'} => p.aux_lem_530 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (a := a) (b := a')
    have aux_sym_10539 := fun {a a'} => p.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (a := a) (b := a')
    obtain ⟨l, hl⟩ := LinearMap.exists_extend (p := U)
      ⟨⟨fun a => p.val a.1, fun a a' => va a.2 a'.2⟩, fun e a => p.aux_lem_119 hC e a.2⟩
    have l1 : ∀ a ∈ M.ring hC β, l a = p.val a := fun a h => LinearMap.congr_fun hl ⟨a, h.1 p p1⟩
    have aux_sym_838 : p.val (M.par (S.aux_sym_2786 β)) = ζ := mul_left_cancel₀ (show ζ ≠ 0 from fun h => c0 (by simp [← aux_sym_7014, h])) <| by
      rw [← sq, aux_sym_7014, ← p2, ← aux_sym_10539 (x1.1 p p1) (aux_sym_2778.1 p p1), c2, p.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926]
    refine ⟨l, (l1 1 (one_mem _)).trans (p.aux_lem_319 hC), fun a h => ⟨l1 a h ▸ (hm.value β a h).2 p p1, fun a' h' => ?_⟩⟩
    rw [map_add, map_add, l1 _ (mul_mem x1 h), l1 _ (mul_mem aux_sym_2778 h'), aux_sym_10539 (x1.1 p p1) (h.1 p p1),
      aux_sym_10539 (aux_sym_2778.1 p p1) (h'.1 p p1), p2, aux_sym_838, l1 a h, l1 a' h', mul_add]
  obtain ⟨l, l1, aux_sym_1247⟩ := pt ξ rfl rfl
  obtain ⟨m, m1, aux_sym_1112⟩ := pt (-ξ) (neg_sq ξ) (b.1.map_neg ξ)
  have le : ∀ l : F →ₗ[Ω] Ω, ∀ a, b.1 (l a - algebraMap L Ω (M.ev β a)) < 1 → b.1 (l a) ≤ 1 := fun l a h => by
    simpa using b.1.map_add_le h.le (b.alg_hom_le_lem (M.ev β a))
  have aux_sym_3724 : ∀ a ∈ M.ring hC β, b.1 (l a - m a) ≤ b.1 ξ := fun a h => by
    obtain ⟨e, -, u, hu, v, aux_sym_6589, rfl⟩ := sp a h
    have k := (M.ring hC β).add_mem hu aux_sym_6589
    have : l (algebraMap Ω F e + M.par β * u + M.par (S.aux_sym_2786 β) * v) -
        m (algebraMap Ω F e + M.par β * u + M.par (S.aux_sym_2786 β) * v) = ξ * (l (u + v) + m (u + v)) := by
      rw [add_assoc, l.map_add, m.map_add, (aux_sym_1247 u hu).2 v aux_sym_6589, (aux_sym_1112 u hu).2 v aux_sym_6589, Algebra.algebraMap_eq_smul_one,
        map_smul, map_smul, l1, m1]
      ring
    rw [this, map_mul]
    exact mul_le_of_le_one_right' (b.1.map_add_le (le l _ (aux_sym_1247 _ k).1) (le m _ (aux_sym_1112 _ k).1))
  have aux_sym_10448 : ∀ a, auxDef_5431 M β a → b.1 (((2⁻¹ : Ω) • (l + m)) a) ≤ b.1 (ξ ^ 2) := by
    rintro _ ⟨u, hu, v, aux_sym_6589, rfl⟩
    rw [LinearMap.smul_apply, LinearMap.add_apply, (aux_sym_1247 u hu).2 v aux_sym_6589, (aux_sym_1112 u hu).2 v aux_sym_6589, smul_eq_mul, map_mul, aux_sym_6691,
      one_mul, neg_mul, ← sub_eq_add_neg, ← mul_sub, sq, map_mul, map_mul]
    exact mul_le_mul_right (aux_sym_3724 _ ((M.ring hC β).add_mem hu aux_sym_6589)) _
  have aux_sym_9003 : ((2⁻¹ : Ω) • (l + m)) 1 = 1 := by
    rw [LinearMap.smul_apply, LinearMap.add_apply, l1, m1, smul_eq_mul]
    norm_num
  refine ⟨(2⁻¹ : Ω) • (l + m), aux_sym_9003, fun a h => ⟨?_, aux_sym_10146 ▸ ⟨aux_sym_10448 a, fun h' => ?_⟩⟩⟩
  · have : ((2⁻¹ : Ω) • (l + m)) a - algebraMap L Ω (M.ev β a) =
        2⁻¹ * (l a - algebraMap L Ω (M.ev β a) + (m a - algebraMap L Ω (M.ev β a))) := by
      rw [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
      ring
    rw [this, map_mul, aux_sym_6691, one_mul]
    exact b.1.map_add_lt (aux_sym_1247 a h).1 (aux_sym_1112 a h).1
  · obtain ⟨e, -, u, hu, v, aux_sym_6589, rfl⟩ := sp a h
    have k := b.1.map_sub_le h' (aux_sym_10448 _ ⟨u, hu, v, aux_sym_6589, rfl⟩)
    rw [← map_sub, add_assoc, add_sub_cancel_right, Algebra.algebraMap_eq_smul_one, map_smul, aux_sym_9003, smul_eq_mul,
      mul_one] at k
    refine ⟨u + M.par (S.aux_sym_2786 β) * algebraMap Ω F (e / ξ ^ 2), (M.ring hC β).add_mem hu (mul_mem aux_sym_2778
      (M.alg_hom_mem_of_valuation_nnreal_lem_2 hC hM.toAuxStruct159 β (by rw [map_div₀]; exact div_le_one_of_le₀ k zero_le))), v, aux_sym_6589, ?_⟩
    rw [mul_add, ← mul_assoc, c2, ← map_mul, mul_div_cancel₀ _ c0]
    ring

end aux_sym_5167.AuxNs6225.Loc
