import Proofs.IntermediateField.IntermediateFieldDerivationPoly22

namespace aux_sym_5167.AuxNs99
open aux_sym_6463.V AuxNs5329
open scoped Classical

theorem aux_lem_11582 (h : AuxStruct190) : AuxNs1157 := by
  intro K L _ _ _ _ _ _ W hW m Q d hQ hg hd
  obtain ⟨C, hC⟩ := exists_of_derivation_lem_6 hd
  obtain ⟨_, ν, hν⟩ := aux_lem_33086 h hW hQ hg
  obtain ⟨_, ν, hν, ht⟩ := aux_exists_lem_253 h hW ν hν
  obtain ⟨f, η, H⟩ := aux_exists_lem_196 h hW hd hC ν hν ht
  obtain ⟨e, ind, sp, red, he⟩ := h.lattice K L W hW f H.aux_sym_79 (aux_sym_2217 (2 • (aux_sym_3308 K f)⁻)) inferInstance
  have H' : ∀ b : Bool, aux_sym_8530 W Q d C (if b then f⁻¹ else f) (if b then η * f ^ 2 else η) := by
    rintro (_ | _)
    exacts [H, H.aux_decl_130 h hW hd hC]
  choose s hs aux_sym_5928 using fun b => (H' b).AuxNs334 h hW hd hC
  let Δ : aux_sym_2482 K L m := ⟨_, fun i => η * e i, f, η, s⟩
  have h0 : ∀ y, AuxNs1362 W.toSubring Δ.e y ↔ y ∈ aux_sym_2217 (16 • (C + ∑ j, aux_sym_283 (Q j))) ∧ ∀ V ∈ aux_decl_481 W f, y / η ∈ V.V := by
    intro y
    obtain ⟨y, rfl⟩ : ∃ x, y = η * x := ⟨y / η, (mul_div_cancel₀ _ H.ne).symm⟩
    rw [H.aux_iff_lem_47, mul_div_cancel_left₀ _ H.ne, ← he]
    refine exists_congr fun a => and_congr_right fun _ => ?_
    simp only [Δ, ← mul_smul_comm, ← Finset.mul_sum, mul_right_inj' H.ne]
  have h1 : ∀ b y, AuxNs1362 W.toSubring Δ.e y ↔ y ∈ aux_sym_2217 (16 • (C + ∑ j, aux_sym_283 (Q j))) ∧
      ∀ V ∈ aux_decl_481 W (Δ.φ b), y / Δ.u b ∈ V.V := by
    rintro (_ | _) y
    · exact h0 y
    · rw [h0]
      change _ ↔ _ ∧ ∀ V ∈ aux_decl_481 W f⁻¹, y / (η * f ^ 2) ∈ V.V
      rw [(h.closure K L W hW f H.aux_sym_79).2.2.1]
      refine and_congr_right fun _ => forall₂_congr fun V hV => ?_
      simp only [← V.V.valuation_le_one_iff, map_div₀, map_mul, map_pow, aux_eq_lem_13486 hV, one_pow, mul_one]
  have ring : ∀ b, Δ.ring W.toSubring b = aux_sym_2147 W.toSubring (Δ.φ b) := fun b => (H' b).aux_eq_lem_8478 h hW (h1 b)
  have int : ∀ b i, Δ.e i / Δ.u b ∈ aux_sym_2147 W.toSubring (Δ.φ b) := fun b i => (ring b).le (aux_sym_6336 ⟨i, rfl⟩)
  have aux_sym_2758 : ∀ i, Δ.e i / Δ.η = e i := fun i => mul_div_cancel_left₀ _ H.ne
  refine ⟨Δ, H.aux_sym_79, ind.map' (LinearMap.mulLeft K η) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ H.ne)),
    fun C' hC' => ?_, fun b => ⟨(h1 b _).2 ⟨?_, fun V _ => ?_⟩, (ring b).ge (of_subring_lem_8 _ _ (aux_sym_6336 rfl))⟩, int,
    fun b => aux_lem_415 h hW (H' b).aux_sym_79 (ring b), fun b c hc => ?_, fun b => ?_, fun b => ?_, ?_⟩
  · obtain rfl : C' = C := Finsupp.ext fun P => (hC' P).trans (hC P).symm
    change Submodule.span K (Set.range (LinearMap.mulLeft K η ∘ e)) = _
    rw [Set.range_comp, Submodule.span_image, sp]
    ext y
    exact ⟨fun ⟨x, hx, c⟩ => c ▸ (H.aux_iff_lem_47 x).2 hx, fun c => ⟨y / η, (H.aux_iff_lem_47 _).1
      (by rwa [mul_div_cancel₀ _ H.ne]), mul_div_cancel₀ _ H.ne⟩⟩
  · refine (aux_iff_lem_1617 (H' b).ne).2 ?_
    rw [(H' b).div]
    exact nsmul_nonneg (negPart_nonneg _) 2
  · rw [div_self (a := Δ.u b) (H' b).ne]; exact one_mem _
  · obtain ⟨c₁, c₂, c₃, c₄⟩ := hs b c hc
    have c₀ : c.φ = Δ.φ b := c₁
    exact ⟨c₀, c₃, (ring b).ge (c₀ ▸ c₂.1), fun i => c₂.2.1 (c₀ ▸ int b i), c₄⟩
  · rw [ring]; exact aux_sym_5928 b
  · obtain ⟨β, p, i, a, a', a'', -⟩ := (h.frame K L W hW (Δ.φ b) (H' b).aux_sym_79).2.2
    exact ⟨β, p, i, fun j => (ring b).ge (a j), a', a''⟩
  · simp only [ring, aux_sym_2758]
    exact aux_decl_343 h hW H.aux_sym_79 (fun i => aux_sym_2758 i ▸ int false i) red

end aux_sym_5167.AuxNs99
