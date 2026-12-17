import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



namespace AuxNs6238
open CategoryTheory AlgebraicGeometry

theorem aux_eq_lem_5790 (aux_sym_8707 : AuxNs1781) {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L]
    {p : Spec (.of L) ⟶ X} {f : X.functionField} {z z' : L} (h : algHomDef_4 p f z) (h' : algHomDef_4 p f z') :
    z = z' := by
  obtain ⟨⟨ψ, hψ, -⟩, -⟩ := aux_sym_8707 X L p
  obtain ⟨a, rfl⟩ := (hψ f z).1 h
  obtain ⟨b, rfl⟩ := (hψ f z').1 h'
  rfl

theorem aux_sym_99 (hG : AuxStruct43) {E : Type} [Field E] [NumberField E] (C : AuxNs2369 E) :
    Algebra.Transcendental E C.field := by
  obtain ⟨⟨x, hx, -⟩, -⟩ := (hG.words' E C).1
  exact Algebra.transcendental_def.mpr ⟨x, hx⟩

theorem aux_lem_130 {Φ : AuxStruct314} (P : Φ.AuxStruct203) : Algebra.FiniteType P.A P.B :=
  HasRingHomProperty.appLE @LocallyOfFiniteType Φ.π inferInstance ⟨P.V, P.fld_774⟩
    ⟨P.U, P.affine⟩ P.le

theorem aux_decl_337 {K : Type} [Field K] (x y d ε κ : K) (m : ℕ) (hd : d ≠ 0) (hε : ε ≠ 0)
    (hκ : κ ≠ 0) :
    x * κ ^ m * (y / (d * ε * κ)) ^ m = x * ε⁻¹ ^ m * (y / d) ^ m := by
  rw [div_pow, div_pow, mul_pow, mul_pow, inv_pow]
  field_simp

end AuxNs6238

theorem aux_lem_845 : auxDef_1703 := by
  intro hG hCD h_step_36310 hL h_step_22745 h_step_39834 aux_sym_9614 h_step_41516 h_step_44574 h_step_36822 Φ P n m N h_step_35481
  classical
  have aux_sym_8921 : ∀ l, ∃ aux_sym_7762, auxDef_8461 P.A (P.u l) (P.δ (P.u l)) aux_sym_7762 :=
    fun l => hCD P.A P.B P.δ P.fld_2489 (P.u l)
  choose aux_sym_10849 h_step_3918 using aux_sym_8921
  have h_step_17637 : ∀ a : P.g, auxDef_12003 P.B (a : P.A) := fun a => h_step_36822 Φ P.toAuxStruct203 a h_step_35481 fun τ hτ =>
    (P.smooth τ (Φ.T.basicOpen_le _ hτ)).2 ⟨a, a.2, hτ⟩
  have h_step_43670 := fun (l : Fin P.n) (a : P.g) => h_step_36310 P.A P.B a a (P.u l) (P.δ (P.u l)) (aux_sym_10849 l) n
    (AuxNs6238.aux_lem_130 P.toAuxStruct203) (h_step_3918 l) (h_step_17637 a)
  choose ch hch using h_step_43670
  obtain ⟨M', hM'⟩ := hL P.n m N
  have : Fintype P.g := P.finite.fintype
  refine ⟨P.n * Fintype.card P.g + ∑ l, aux_sym_10849 l, ∑ l, ∑ a : P.g, ch l a, M', ?_⟩
  intro E _ _ φ τ κ z G aux_sym_4336 h_step_46747
  by_cases hU : aux_sym_234 φ.q ∈ P.U
  swap
  · refine ⟨∅, by simp, by simp, ?_⟩
    intro β η η' _ hb _
    exact absurd hb.1 hU
  obtain ⟨t, ρ, hres⟩ := (h_step_41516 Φ E φ P.toAuxStruct203).1 hU
  obtain ⟨hgen, -⟩ := (h_step_41516 Φ E φ P.toAuxStruct203).2 t ρ hres
  obtain ⟨⟨ψ, hψ, h_step_23711⟩, -⟩ := h_step_22745 Φ.X φ.C.field φ.q
  have hc : Φ.c (aux_sym_234 φ.q) ≠ 0 := (aux_sym_9614 Φ _).1
  have h_step_12282 : AuxNs5534 (aux_sym_234 φ.q) (P.e / Φ.c (aux_sym_234 φ.q)) := P.unit _ hU
  set ε := ψ ⟨P.e / Φ.c (aux_sym_234 φ.q), h_step_12282.2.1⟩ with h_step_14735
  have hε : ε ≠ 0 := (h_step_23711 _).2 h_step_12282
  have hκ : κ ≠ 0 := by
    rintro rfl
    exact aux_sym_4336.1 (zero_smul _ _)
  have aux_sym_6589 : ∀ b, ∃ h, ψ ⟨P.ι b, h⟩ = ρ b := fun b => (hψ _ _).1 (hres.2.2 b)
  have hD : ∀ l, KaehlerDifferential.D E φ.C.field (ρ (P.u l)) =
      (ρ (P.δ (P.u l)) * ε * κ) • KaehlerDifferential.D E φ.C.field τ := by
    intro l
    obtain ⟨h1, e1⟩ := aux_sym_6589 (P.δ (P.u l))
    have h_step_44231 : Φ.AuxNs215 (Φ.c (aux_sym_234 φ.q)) (P.ι (P.u l))
        (P.ι (P.δ (P.u l)) * (P.e / Φ.c (aux_sym_234 φ.q))) := by
      unfold AuxStruct314.AuxNs215
      rw [P.slope (P.u l)]
      congr 1
      field_simp
    have aux_sym_1515 : algHomDef_4 φ.q (P.ι (P.δ (P.u l)) * (P.e / Φ.c (aux_sym_234 φ.q))) (ρ (P.δ (P.u l)) * ε) :=
      (hψ _ _).2 ⟨mul_mem h1 h_step_12282.2.1, by
        rw [show (⟨_, mul_mem h1 h_step_12282.2.1⟩ : aux_sym_5398 (aux_sym_234 φ.q)) =
          ⟨_, h1⟩ * ⟨_, h_step_12282.2.1⟩ from rfl, map_mul, e1]⟩
    rw [aux_sym_4336.2 _ _ _ _ h_step_44231 (hres.2.2 _) aux_sym_1515, smul_smul]
  have aux_sym_6778 := AuxNs6238.aux_sym_99 hG φ.C
  let cell : Fin P.n × P.g → φ.C.field × φ.C.field × E := fun p =>
    (ρ (P.u p.1), ρ (P.δ (P.u p.1)) * ε * κ, t p.2)
  let S := (Finset.univ : Finset (Fin P.n × P.g)).filter
    (fun p => ρ (P.δ (P.u p.1)) ≠ 0 ∧ t p.2 ≠ 0)
  refine ⟨S.image cell, ?_, ?_, ?_⟩
  · refine (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_add_right _ _
  · intro w hw
    obtain ⟨⟨l, a⟩, hp, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨-, hd, aux_sym_7163⟩ := Finset.mem_filter.1 hp
    refine ⟨hD l, mul_ne_zero (mul_ne_zero hd hε) hκ, ?_, aux_sym_7163, ?_⟩
    · refine ((h_step_3918 l E φ.C.field t ρ hgen hd).2).trans ?_
      refine (Finset.single_le_sum (f := aux_sym_10849) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)).trans ?_
      exact Nat.le_add_left _ _
    · refine (hch l a E φ.C.field t ρ z G aux_sym_6778 hgen hd aux_sym_7163 h_step_46747).trans ?_
      have h0 : (0 : ℝ) ≤ numberFieldMvpolyCoeffDef G + Module.finrank ℚ E := by
        unfold numberFieldMvpolyCoeffDef
        have := Finset.sum_nonneg (s := G.support) fun m _ => Height.zero_le_logHeight₁ (G.coeff m)
        positivity
      refine mul_le_mul_of_nonneg_right ?_ h0
      have : ch l a ≤ ∑ l, ∑ a : P.g, ch l a :=
        (Finset.single_le_sum (f := fun a => ch l a) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ a)).trans
          (Finset.single_le_sum (f := fun l => ∑ a : P.g, ch l a) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ l))
      exact_mod_cast this
  · intro β η η' hβ hb aux_sym_600
    obtain ⟨w, h_step_49006, hw⟩ := hb.2 _ (Set.mem_insert _ _)
    have aux_sym_7917 : ∀ b, P.ι b ∈ P.aux_sym_10183 → ρ b ∈ β N := by
      intro b hb'
      obtain ⟨y, hy, hvy⟩ := hb.2 _ (Set.mem_insert_of_mem _ hb')
      rwa [AuxNs6238.aux_eq_lem_5790 h_step_22745 (hres.2.2 b) hvy]
    have hwe : w = η' * ε⁻¹ ^ m := by
      obtain ⟨h1, e1⟩ := (hψ _ _).1 aux_sym_600
      obtain ⟨h2, e2⟩ := (hψ _ _).1 hw
      have he : P.e ≠ 0 := by
        intro h0
        exact h_step_12282.1 (by rw [h0, zero_div])
      have hinv : ψ ⟨(P.e / Φ.c (aux_sym_234 φ.q))⁻¹, h_step_12282.2.2⟩ = ε⁻¹ := by
        refine eq_inv_of_mul_eq_one_right ?_
        rw [h_step_14735, ← map_mul, ← map_one ψ]
        congr 1
        exact Subtype.ext (mul_inv_cancel₀ h_step_12282.1)
      have hsplit : (⟨η / P.e ^ m, h2⟩ : aux_sym_5398 (aux_sym_234 φ.q)) =
          ⟨η / Φ.c (aux_sym_234 φ.q) ^ m, h1⟩ * ⟨(P.e / Φ.c (aux_sym_234 φ.q))⁻¹, h_step_12282.2.2⟩ ^ m := by
        apply Subtype.ext
        change η / P.e ^ m = η / Φ.c (aux_sym_234 φ.q) ^ m * ((P.e / Φ.c (aux_sym_234 φ.q))⁻¹) ^ m
        rw [inv_div, div_pow]
        field_simp
      rw [← e2, hsplit, map_mul, map_pow, e1, hinv]
    obtain ⟨h_step_34913, -⟩ := hres.2.1 0
    obtain ⟨a, ha, hab⟩ := (P.smooth _ h_step_34913).1 (h_step_44574 Φ E φ).2
    obtain ⟨χ, hχ⟩ := ((h_step_39834 Φ.T P.V E).1 φ.t).1 h_step_34913
    have aux_sym_7163 : t a ≠ 0 := by
      rw [← ((hχ a).1 (t a)).1 (hres.2.1 a)]
      exact (hχ a).2.2 hab
    have h_step_30364 : ∀ x : P.A, ρ (algebraMap P.A P.B x) = algebraMap E φ.C.field (t x) :=
      fun x => RingHom.congr_fun hgen.1 x
    set e : Fin P.n → φ.C.field := fun l => ρ (P.δ (P.u l)) with h_step_43349
    have hsa : algebraMap E φ.C.field (t a) = ∑ l, ρ (P.h a l) * e l := by
      rw [← h_step_30364, P.eq' a ha, map_sum]
      simp only [map_mul, h_step_43349]
    have aux_sym_10045 : ∀ l, ρ (P.u l) = ∑ l', ρ (P.γ l l') * e l' := by
      intro l
      conv_lhs => rw [P.eq l]
      rw [map_sum]
      simp only [map_mul, h_step_43349]
    have aux_sym_8036 : e ≠ 0 := by
      intro h0
      apply aux_sym_7163
      apply (algebraMap E φ.C.field).injective
      rw [hsa, map_zero]
      simp [h0]
    obtain ⟨l, h_step_16731, hl⟩ := (hM' φ.C.field β e hβ).2 aux_sym_8036
    refine ⟨cell (l, ⟨a, ha⟩), Finset.mem_image_of_mem _ (Finset.mem_filter.2
      ⟨Finset.mem_univ _, h_step_16731, aux_sym_7163⟩), ?_, ?_, ?_⟩
    · exact hβ.mono N M' (aux_sym_7917 _ ⟨_, Or.inl (Or.inl ⟨l, rfl⟩), rfl⟩)
    · have key := hl (fun l' => ρ (P.γ l l')) w
        (fun l' => aux_sym_7917 _ ⟨_, Or.inl (Or.inr ⟨(l, l'), rfl⟩), rfl⟩) h_step_49006
      rw [← aux_sym_10045, hwe] at key
      convert key using 1
      exact AuxNs6238.aux_decl_337 _ _ _ _ _ _ h_step_16731 hε hκ
    · have key := hl (fun l' => ρ (P.h a l')) w
        (fun l' => aux_sym_7917 _ ⟨_, Or.inr ⟨a, ha, l', trivial, rfl⟩, rfl⟩) h_step_49006
      rw [← hsa, hwe] at key
      convert key using 1
      exact AuxNs6238.aux_decl_337 _ _ _ _ _ _ h_step_16731 hε hκ

end aux_sym_5167.AuxNs2369.AuxNs409
