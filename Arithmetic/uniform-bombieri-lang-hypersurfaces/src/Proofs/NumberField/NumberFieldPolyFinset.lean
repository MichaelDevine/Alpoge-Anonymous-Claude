import Proofs.NumberField.NumberFieldPlacePoly3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace AuxNs604.AuxStruct23
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem of_poly_lem_72 {L : Type} [Field L] (G : L[X][X]) (n : ℕ) : ∀ v, aux_decl_607 G n v → aux_decl_607 (swap G) n v := by
  induction n with
  | zero => exact fun v _ => of_poly_lem_230 _ v
  | succ n ih =>
    intro v h
    rw [iff_of_poly_lem_7] at h ⊢
    rw [Bivariate.swap_swap_apply]
    exact ⟨h.2.1, h.1, fun r hr => ih r (h.2.2.2 r hr), fun r hr => ih r (h.2.2.1 r hr)⟩

private theorem aux_sym_3137 {L : Type} [Field L] {G H : L[X][X]} (h : G ∣ H) {z : L × L} (hz : ev G z = 0) : ev H z = 0 := by
  obtain ⟨R, rfl⟩ := h
  unfold ev at hz ⊢
  rw [evalEval_mul, hz, zero_mul]

theorem aux_sym_1340 : aux_decl_683 → polyFinrankSubmoduleDef → aux_sym_6541 → aux_sym_10280 → AuxNs13 → aux_sym_7586 := by
  intro aux_sym_4793 aux_sym_6912 aux_sym_6317 e1 aux_sym_8291 K L _ _ _ _ S aux_sym_4578 h_step_6216
  have one : ∀ (S : AuxStruct10 K L) (aux_sym_4578 aux_sym_1797 : L[X][X]), S.AuxNs392 aux_sym_4578 → S.auxDef_4857 aux_sym_4578 aux_sym_1797 → aux_decl_550 aux_sym_1797 = 1 := by
    intro S aux_sym_4578 aux_sym_1797 hp hh
    obtain ⟨ρ, hρ⟩ := e1 K L S aux_sym_4578 aux_sym_1797 hp.1 hh
    by_contra h
    exact aux_sym_8291 K L S aux_sym_4578 aux_sym_1797 aux_sym_1797 ρ ρ ⟨hp, hh, hh, hρ, hρ, le_rfl, (mul_comm _ _).le, fun h' => h h'.1⟩
  have aux_sym_2220 := fun G : L[X][X] => aux_sym_6912 L S.P.m S.P.m 0 0 G 0
  have aux_sym_5617 : ∀ (G : L[X][X]) (x y : L), ev (swap G) (y, x) = ev G (x, y) := fun G x y => (aux_sym_2220 G).2.2.2.2.2.2.1 (x, y)
  obtain ⟨Λ', hΛ⟩ := aux_sym_4793 K L S.s S.s' S.P.p₀ S.Λ
  let S' : AuxStruct10 K L := ⟨S.P, S.U, S.s', S.s, Λ', S.A', S.A, S.X, S.t, S.hD, S.hU, hΛ ▸ S.hwt, S.hX, S.fits', S.aux_sym_1605⟩
  have h_step_32167 : S'.AuxNs392 (swap aux_sym_4578) :=
    ⟨⟨by simpa using h_step_6216.1.1, (aux_sym_2220 aux_sym_4578).2.2.2.1.1 h_step_6216.1.2.1, fun x hx =>
      ⟨(aux_sym_5617 aux_sym_4578 _ _).trans (h_step_6216.1.2.2 x hx).1, (aux_sym_5617 aux_sym_4578 _ _).trans (h_step_6216.1.2.2 x hx).2⟩⟩,
      fun x hx => ⟨of_poly_lem_72 _ _ _ (h_step_6216.2 x hx).2, of_poly_lem_72 _ _ _ (h_step_6216.2 x hx).1⟩⟩
  have one' : ∀ aux_sym_1797, S.auxDef_4857 aux_sym_4578 aux_sym_1797 → polyDef_208 aux_sym_1797 = 1 := by
    intro aux_sym_1797 hh
    rw [← (aux_sym_2220 aux_sym_1797).2.2.2.2.2.2.2.1]
    refine one S' (swap aux_sym_4578) (swap aux_sym_1797) h_step_32167 ⟨(aux_sym_2220 aux_sym_1797).2.2.2.2.2.2.2.2.2.1 _ hh.1, _root_.map_dvd swap hh.2.1, ?_⟩
    refine hh.2.2.trans_le (card_le_card fun x hx => ?_)
    exact mem_filter.2 ⟨(mem_filter.1 hx).1, (aux_sym_5617 aux_sym_1797 _ _).trans (mem_filter.1 hx).2⟩
  have assoc : ∀ O₁ O₂, S.auxDef_4857 aux_sym_4578 O₁ → S.auxDef_4857 aux_sym_4578 O₂ → Associated O₁ O₂ := by
    intro O₁ O₂ h₁ h₂
    obtain ⟨ρ₁, r₁⟩ := e1 K L S aux_sym_4578 O₁ h_step_6216.1 h₁
    obtain ⟨ρ₂, r₂⟩ := e1 K L S aux_sym_4578 O₂ h_step_6216.1 h₂
    have a₁ := one S aux_sym_4578 O₁ h_step_6216 h₁
    have a₂ := one S aux_sym_4578 O₂ h_step_6216 h₂
    have b₁ := one' O₁ h₁
    have b₂ := one' O₂ h₂
    by_contra h
    rcases le_total ρ₁ ρ₂ with r | r
    · exact aux_sym_8291 K L S aux_sym_4578 O₁ O₂ ρ₁ ρ₂ ⟨h_step_6216, h₁, h₂, r₁, r₂, r, by rw [a₁, a₂, b₁, b₂], fun h' => h h'.2⟩
    · exact aux_sym_8291 K L S aux_sym_4578 O₂ O₁ ρ₂ ρ₁ ⟨h_step_6216, h₂, h₁, r₂, r₁, r, by rw [a₁, a₂, b₁, b₂], fun h' => h h'.2.symm⟩
  obtain ⟨F, hF, cover, hfac⟩ := (aux_sym_6317 L S.P.m aux_sym_4578 h_step_6216.1.1 h_step_6216.1.2.1).1
  have hm := S.P.aux_sym_1236
  have hN : S.P.m ≤ S.P.N := by
    have hM' : 0 < S.P.M' := lt_of_lt_of_le (by have := S.P.hQ; have := S.P.hD; positivity) S.P.hM'
    refine le_trans ?_ S.P.hN
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    have : S.P.m ≤ S.P.m ^ 3 := Nat.le_self_pow three_ne_zero _
    omega
  have aux_sym_10761 : ((F.filter fun aux_sym_1797 => ¬ S.auxDef_4857 aux_sym_4578 aux_sym_1797).biUnion S.on).card ≤ 2 * S.P.m * S.P.N := by
    refine (card_biUnion_le_card_mul _ _ S.P.N fun aux_sym_1797 hO => ?_).trans
      (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hF))
    obtain ⟨hO, hn⟩ := mem_filter.1 hO
    by_contra hc
    push Not at hc
    have inj : Function.Injective S.aux_sym_92 := fun a b h => S.s.injective (congrArg Prod.fst h)
    refine hn ⟨(hfac aux_sym_1797 hO).2 ((S.on aux_sym_1797).image S.aux_sym_92) ?_ ?_ ?_ ?_, (hfac aux_sym_1797 hO).1, hc⟩
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      exact (mem_filter.1 hx).2
    · intro z hz z' hz' h
      obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_coe.1 hz)
      obtain ⟨x', -, rfl⟩ := mem_image.1 (mem_coe.1 hz')
      rw [S.s.injective h]
    · intro z hz z' hz' h
      obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_coe.1 hz)
      obtain ⟨x', -, rfl⟩ := mem_image.1 (mem_coe.1 hz')
      rw [S.s'.injective h]
    · rw [card_image_of_injective _ inj]; omega
  have aux_sym_4293 : ∀ X' : Finset K, (∀ aux_sym_1797, S.auxDef_4857 aux_sym_4578 aux_sym_1797 → S.on aux_sym_1797 ⊆ X') → S.X.card ≤ X'.card + 2 * S.P.m * S.P.N := by
    intro X' h
    refine le_trans (card_le_card fun x hx => ?_) ((card_union_le X' _).trans (Nat.add_le_add_left aux_sym_10761 _))
    obtain ⟨aux_sym_1797, hO, hz⟩ := cover _ (h_step_6216.1.2.2 x hx).1
    have hon : x ∈ S.on aux_sym_1797 := mem_filter.2 ⟨hx, hz⟩
    by_cases hh : S.auxDef_4857 aux_sym_4578 aux_sym_1797
    · exact mem_union_left _ (h aux_sym_1797 hh hon)
    · exact mem_union_right _ (mem_biUnion.2 ⟨aux_sym_1797, mem_filter.2 ⟨hO, hh⟩, hon⟩)
  by_cases hex : ∃ aux_sym_1797, S.auxDef_4857 aux_sym_4578 aux_sym_1797
  · obtain ⟨aux_sym_1797, hO⟩ := hex
    obtain ⟨aux_sym_5730, dX⟩ := (aux_sym_6912 L 1 1 0 0 aux_sym_1797 0).2.2.2.2.2.1.1 ⟨(one S aux_sym_4578 aux_sym_1797 h_step_6216 hO).le, (one' aux_sym_1797 hO).le⟩
    have e : aux_sym_1797 = C (C ((aux_sym_1797.coeff 1).coeff 1) * X + C ((aux_sym_1797.coeff 1).coeff 0)) * X +
        C (C ((aux_sym_1797.coeff 0).coeff 1) * X + C ((aux_sym_1797.coeff 0).coeff 0)) := by
      rw [← eq_X_add_C_of_natDegree_le_one (dX 1), ← eq_X_add_C_of_natDegree_le_one (dX 0)]
      exact eq_X_add_C_of_natDegree_le_one aux_sym_5730
    refine ⟨(aux_sym_1797.coeff 1).coeff 1, (aux_sym_1797.coeff 0).coeff 1, (aux_sym_1797.coeff 1).coeff 0, (aux_sym_1797.coeff 0).coeff 0, ?_, S.on aux_sym_1797,
      filter_subset _ _, aux_sym_4293 _ fun O h x hx => mem_filter.2 ⟨(mem_filter.1 hx).1,
        aux_sym_3137 (assoc O aux_sym_1797 h hO).dvd (mem_filter.1 hx).2⟩, fun x hx => ?_⟩
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      rw [h₁, h₂, h₃, h₄] at e
      exact hO.1.1.ne_zero (by simpa using e)
    · have h := (mem_filter.1 hx).2
      rw [e] at h
      simp only [ev, AuxStruct10.aux_sym_92, evalEval_add, evalEval_mul, evalEval_C, evalEval_X, eval_add, eval_mul, eval_C,
        eval_X] at h
      linear_combination h
  · exact ⟨1, 0, 0, 0, fun h => one_ne_zero h.1, ∅, empty_subset _, aux_sym_4293 _ fun O h => absurd ⟨O, h⟩ hex,
      fun x hx => absurd hx (notMem_empty x)⟩

end AuxNs604.AuxStruct23
