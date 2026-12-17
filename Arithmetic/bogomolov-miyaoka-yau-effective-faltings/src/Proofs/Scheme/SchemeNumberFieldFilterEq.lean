import Proofs.General.AuxDefs36

namespace aux_sym_5167.AuxNs2369.aux_sym_126
open CategoryTheory AlgebraicGeometry Module NumberField Height Filter AuxNs409 AuxStruct314

namespace AuxNs1714
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {p : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}

theorem aux_eq_lem_5790 (hV : AuxNs1781) (h : algHomDef_4 p f a) (h' : algHomDef_4 p f b) : a = b := by
  obtain ⟨ψ, hψ, -⟩ := (hV X L p).1
  obtain ⟨_, rfl⟩ := (hψ f a).1 h
  obtain ⟨_, rfl⟩ := (hψ f b).1 h'
  rfl

theorem aux_sym_6685 (hV : AuxNs1781) (h : algHomDef_4 p f a) : a ≠ 0 ↔ AuxNs5534 (aux_sym_234 p) f := by
  obtain ⟨ψ, hψ, h2⟩ := (hV X L p).1
  obtain ⟨_, rfl⟩ := (hψ f a).1 h
  exact h2 _

theorem aux_exists_lem_69 (h : f ∈ aux_sym_5398 (aux_sym_234 p)) : ∃ a, algHomDef_4 p f a :=
  let ⟨u, hu⟩ := h
  ⟨_, u, hu, rfl⟩

theorem aux_lem_10141 (h : algHomDef_4 p f a) (h' : algHomDef_4 p g b) : algHomDef_4 p (f * g) (a * b) := by
  obtain ⟨u, rfl, rfl⟩ := h
  obtain ⟨v, rfl, rfl⟩ := h'
  exact ⟨u * v, map_mul _ _ _, map_mul _ _ _⟩

theorem aux_lem_26912 (h : algHomDef_4 p f a) (n : ℕ) : algHomDef_4 p (f ^ n) (a ^ n) := by
  obtain ⟨u, rfl, rfl⟩ := h
  exact ⟨u ^ n, map_pow _ _ _, map_pow _ _ _⟩

end AuxNs1714
open AuxNs1714

theorem aux_lem_32470 : auxDef_9294 := by
  intro hK Φ P U a m hm h_step_33826 hu N
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hm
  obtain ⟨d, hd⟩ := hK.fld_1927 _ _ P.δ P.fld_2489 a
  refine ⟨d + 1, N, fun E _ _ φ τ κ H hH aux_sym_4336 _ => ?_⟩
  by_cases hU : aux_sym_234 φ.q ∈ U
  swap
  · exact ⟨∅, by simp, by simp, fun β η η' _ hb _ => absurd hb.1 hU⟩
  obtain ⟨t, ρ, hres⟩ := (hK.fld_1438 Φ E φ P.toAuxStruct203).1 (h_step_33826 hU)
  obtain ⟨hgen, -⟩ := (hK.fld_1438 Φ E φ P.toAuxStruct203).2 t ρ hres
  have hV := hK.fld_782
  have h_step_12282 := P.unit _ (h_step_33826 hU)
  obtain ⟨he, hc⟩ := div_ne_zero_iff.1 h_step_12282.1
  obtain ⟨ε, hε⟩ := aux_exists_lem_69 h_step_12282.2.1
  have hε0 := (aux_sym_6685 hV hε).2 h_step_12282
  have hδ := (aux_sym_6685 hV (hres.2.2 (P.δ a))).2 (hu _ hU)
  have hκ : κ ≠ 0 := fun h => aux_sym_4336.1 (by rw [h, zero_smul])
  have aux_sym_1515 := aux_lem_10141 (hres.2.2 (P.δ a)) hε
  refine ⟨{(ρ a, ρ (P.δ a) * ε * κ, 1)}, by simp, fun z hz => ?_,
    fun β η η' hβ hb hη => ⟨_, Finset.mem_singleton_self _, Or.inr ?_⟩⟩
  · obtain rfl := Finset.mem_singleton.1 hz
    refine ⟨?_, mul_ne_zero (mul_ne_zero hδ hε0) hκ, (hd E _ t ρ hgen hδ).2.trans d.le_succ, one_ne_zero, by simpa⟩
    refine (aux_sym_4336.2 _ _ _ _ ?_ (hres.2.2 a) aux_sym_1515).trans (smul_smul _ _ _)
    rw [AuxNs215, mul_assoc, div_mul_cancel₀ _ hc]
    exact P.slope a
  · obtain ⟨u, hu1, hu2⟩ := hb.2 _ (Set.mem_insert _ _)
    obtain rfl := aux_eq_lem_5790 hV (hres.2.2 a) hu2
    obtain ⟨w, hw1, aux_sym_5848⟩ := hb.2 _ (Set.mem_insert_of_mem _ rfl)
    have h1 : w * (ρ (P.δ a) * ε) ^ (m + 1) = η' * ρ a ^ m := by
      refine aux_eq_lem_5790 hV (aux_lem_10141 aux_sym_5848 (aux_lem_26912 aux_sym_1515 _)) ?_
      convert aux_lem_10141 hη (aux_lem_26912 hu2 m) using 1
      have := (hu _ hU).1
      rw [Nat.add_sub_cancel, mul_pow, mul_pow, div_pow]
      field_simp
    have h2 : η' * κ ^ (m + 1) * (ρ a / (ρ (P.δ a) * ε * κ)) ^ (m + 1) = w * ρ a := by
      rw [div_pow, mul_pow _ κ, ← mul_div_assoc,
        div_eq_iff (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hδ hε0)) (pow_ne_zero _ hκ))]
      linear_combination (-κ ^ (m + 1) * ρ a) * h1
    dsimp only
    rw [h2]
    refine ⟨hβ.mono _ _ hu1, hβ.mul _ _ _ hw1 _ hu1, hβ.mono _ _ ?_⟩
    by_cases h0 : ρ a = 0
    · rwa [h0, div_zero, ← h0]
    · rwa [mul_div_cancel_right₀ _ h0]

end aux_sym_5167.AuxNs2369.aux_sym_126
