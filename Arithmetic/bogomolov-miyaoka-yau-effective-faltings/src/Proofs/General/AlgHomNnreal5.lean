import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem aux_lem_30517 : auxDef_10539 := by
  intro T hI hm L Ω F _ _ _ _ _ _ t₀ hB X b S M hM E c C I sp p hE hc hs hM'
  have hC := T.aux_sym_6199.aux_sym_5632
  refine ⟨fun β => ?_, fun e a ha => ?_⟩
  · refine congrArg₂ (· / ·) ?_ (congrArg X.D (hs.aux_sym_6542 β))
    by_cases h : β ∈ S.aux_decl_114
    · exact ((if_pos ((hs.nodes.1 β).mpr h)).trans (hs.aux_sym_6542 β)).trans (if_pos h).symm
    · exact (if_neg (mt (hs.nodes.1 β).mp h)).trans (if_neg h).symm
  have n1 := (hE _ e.2).1
  have aux_sym_6544 := (hs.nodes.1 _).mpr n1
  obtain ⟨-, -, aux_sym_7167, aux_sym_4350, aux_sym_725, -⟩ := hI L Ω F t₀ hB X b _ _ hM' (S.aux_sym_6542 C e.1)
  have op : I.auxDef_223.aux_sym_2786 (S.aux_sym_6542 C e.1) = S.aux_decl_74 C e none := I.head e
  have aux_sym_5344 := (hc e).aux_sym_6549.2 n1
  have aux_sym_3044 : b.1 (c e.1) ≠ 0 := (zero_le.trans_lt aux_sym_5344).ne'
  have c0 : c e.1 ≠ 0 := (map_ne_zero _).mp aux_sym_3044
  have c1 : algebraMap Ω F (c e.1) ≠ 0 := (map_ne_zero _).mpr c0
  have x0 : M.par e.1 ≠ 0 := fun h => by simpa [h] using (T.loc.coord L Ω F t₀ hB X b S M hM e.1).2.2.1
  have aux_sym_3843 : (M.aux_sym_374 I sp p).par (S.aux_sym_6542 C e.1) = M.par e.1 := hs.aux_sym_6542 _
  have aux_sym_10818 : (M.aux_sym_374 I sp p).par (I.auxDef_223.aux_sym_2786 (S.aux_sym_6542 C e.1)) = algebraMap Ω F (c e.1) / M.par e.1 := by
    rw [op]
    exact (hs.inf e).trans (by rw [(hc e).coord, inv_div])
  have aux_sym_4028 : (M.aux_sym_374 I sp p).v (I.auxDef_223.aux_sym_2786 (S.aux_sym_6542 C e.1)).1 = (C e).m := by rw [op]; rfl
  have sub : ∀ a ∈ M.AuxStruct4 e.1, a ∈ (M.aux_sym_374 I sp p).ring hC (S.aux_sym_6542 C e.1) := fun a h =>
    ⟨fun x hx => h.1 x ((hs.cut e none x).mp (op ▸ (M.aux_sym_374 I sp p).aux_sym_5876.mpr hx)).1, h.2.1,
      aux_sym_4028 ▸ (hc e).mid.2 a h⟩
  have cs : ∀ e₀, b.1 e₀ ≤ b.1 (c e.1) → algebraMap Ω F (e₀ / c e.1) ∈ (M.aux_sym_374 I sp p).ring hC (S.aux_sym_6542 C e.1) :=
    fun e₀ h => (M.aux_sym_374 I sp p).alg_hom_mem_of_valuation_nnreal_lem_2 hC hM'.toAuxStruct159 _ (by
      rw [map_div₀]
      exact div_le_one_of_le₀ h zero_le)
  have up : ∀ a, auxDef_5431 M e.1 a → auxDef_5431 (M.aux_sym_374 I sp p) (S.aux_sym_6542 C e.1) a := by
    rintro _ ⟨u, hu, v, aux_sym_6589, rfl⟩
    obtain ⟨d, -, -, d2⟩ := (hM.par e.1).2.2 n1
    have d3 := congrArg (M.v (S.aux_sym_2786 e.1).1) d2
    rw [map_mul, (T.loc.coord L Ω F t₀ hB X b S M hM _).2.2.1, mul_one, hM.ext] at d3
    refine ⟨u, sub u hu, _, mul_mem (cs d (d3 ▸ aux_sym_5344.le)) (sub v aux_sym_6589), ?_⟩
    rw [aux_sym_3843, aux_sym_10818, map_div₀, ← d2]
    field_simp
  obtain ⟨l, l1, aux_sym_1247⟩ := hm L Ω F t₀ hB X b _ _ hM' _ aux_sym_6544
  have aux_sym_1771 : ∀ e₀, b.1 e₀ ≤ 1 → (auxDef_5431 (M.aux_sym_374 I sp p) (S.aux_sym_6542 C e.1) (algebraMap Ω F e₀) ↔ b.1 e₀ ≤ b.1 (c e.1)) :=
    fun e₀ h => by
    have := (hc e).mid.1.alg_hom_eq_lem_238 c0 0
    rw [map_zero, sub_zero, map_zero, max_eq_left zero_le] at this
    rw [(aux_sym_1247 _ ((M.aux_sym_374 I sp p).alg_hom_mem_of_valuation_nnreal_lem_2 hC hM'.toAuxStruct159 _ h)).2, aux_sym_3843, aux_sym_4028, this, Algebra.algebraMap_eq_smul_one,
      map_smul, l1, smul_eq_mul, mul_one]
  constructor
  · intro h
    obtain ⟨e₀, h0, u, hu, v, aux_sym_6589, e1⟩ := (T.loc.split L Ω F t₀ hB X b S M hM e.1).2 a ha
    have h2 : auxDef_5431 M e.1 (a - algebraMap Ω F e₀) := ⟨u, hu, v, aux_sym_6589, by rw [e1]; ring⟩
    refine ⟨e₀, (aux_sym_1771 e₀ h0).mp ?_, h2⟩
    convert aux_sym_7167 _ _ h (aux_sym_4350 _ (neg_mem (one_mem ((M.aux_sym_374 I sp p).ring hC _))) _ (up _ h2)) using 1
    ring
  · rintro ⟨e₀, h0, h⟩
    simpa using aux_sym_7167 _ _ (up _ h) ((aux_sym_1771 e₀ (h0.trans (hc e).aux_sym_6549.1.le)).mpr h0)

end aux_sym_5167.AuxNs6225.Loc
