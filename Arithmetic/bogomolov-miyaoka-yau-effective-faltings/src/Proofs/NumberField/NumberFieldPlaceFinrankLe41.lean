module
public import Proofs.NumberField.NumberFieldPlaceMatrixDefs2
public import Proofs.General.AuxLemmas740

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain aux_sym_4157

namespace aux_sym_5167.aux_sym_3096

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
  {m M : ℕ} {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {b : Fin m → K}

omit [NumberField F] in
private theorem le_of_place_lem_27 (aux_sym_1264 : ∀ v s t, N v (s + t) ≤ N v s + N v t)
    (aux_sym_2955 : ∀ v (a : F) s, N v (a • s) = v a * N v s) (v : InfinitePlace F) (s : K) : 0 ≤ N v s := by
  have h0 : N v 0 = 0 := by simpa using aux_sym_2955 v 0 s
  have h1 : v (-1 : F) = 1 := by
    show v.1 (-1) = 1
    simp
  have hneg : N v (-s) = N v s := by simpa [h1] using aux_sym_2955 v (-1) s
  have := aux_sym_1264 v s (-s)
  rw [add_neg_cancel, h0, hneg] at this
  linarith

omit [NumberField F] in
private def linearMapDef_75 (h : AuxNs6812 E Λ N M b) : Basis (Fin m) F E :=
  (Basis.span h.linearIndependent).map (LinearEquiv.ofEq _ _ h.span_eq)

omit [NumberField F] in
private theorem aux_eq_lem_6175 (h : AuxNs6812 E Λ N M b) (a : Fin m) :
    (linearMapDef_75 h a : K) = b a := by
  simp [linearMapDef_75, Basis.span_apply]

omit [NumberField F] in
private theorem sum_eq_lem_195 (h : AuxNs6812 E Λ N M b) (s : E) :
    (s : K) = ∑ i, (linearMapDef_75 h).repr s i • b i := by
  calc (s : K) = ((∑ i, (linearMapDef_75 h).repr s i • linearMapDef_75 h i : E) : K) := by
        rw [(linearMapDef_75 h).sum_repr]
    _ = _ := by simp only [Submodule.coe_sum, Submodule.coe_smul, aux_eq_lem_6175]

private def finsetSumDef_53 (h : AuxNs6812 E Λ N M b) (aux_sym_1264 : ∀ v s t, N v (s + t) ≤ N v s + N v t)
    (aux_sym_2955 : ∀ v (a : F) s, N v (a • s) = v a * N v s) : AuxNs3460.AuxNs4416 F E where
  toFun v s := N v s
  add_le v s t := aux_sym_1264 v s t
  smul v a s := aux_sym_2955 v a s
  bounded f w := by
    set e := linearMapDef_75 h
    refine ⟨M * ∑ i, w (f (e i)), fun s => ?_⟩
    have hN := le_of_place_lem_27 aux_sym_1264 aux_sym_2955 w s
    have hf : f s = ∑ i, e.repr s i * f (e i) := by
      conv_lhs => rw [← e.sum_repr s]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
    calc w (f s) = w (∑ i, e.repr s i * f (e i)) := by rw [hf]
      _ ≤ ∑ i, w (e.repr s i) * w (f (e i)) := by
          refine (w.1.sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
          exact map_mul w.1 _ _
      _ ≤ ∑ i, (M * N w s) * w (f (e i)) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [sum_eq_lem_195 h s]
          exact h.aux_sym_9849 w _ i
      _ = (M * ∑ i, w (f (e i))) * N w s := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring

private def submoduleComapDef_5 (E : Submodule F K) (Λ : Submodule (𝓞 F) K) : Submodule (𝓞 F) E :=
  Λ.comap (E.subtype.restrictScalars (𝓞 F))

private theorem aux_lem_7591 (h : AuxNs6812 E Λ N M b) : (submoduleComapDef_5 E Λ).FG := by
  set e := linearMapDef_75 h
  have hM : (M : F) ≠ 0 := Nat.cast_ne_zero.mpr h.pos.ne'
  refine (Submodule.fg_span (Set.finite_range fun a => (M : F)⁻¹ • e a)).of_le fun s hs => ?_
  have h_step_15662 : ∑ i, e.repr s i • b i ∈ Λ := sum_eq_lem_195 h s ▸ hs
  choose z hz using h.integral (e.repr s) h_step_15662
  have hs' : s = ∑ a, z a • ((M : F)⁻¹ • e a) := by
    conv_lhs => rw [← e.sum_repr s]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← algebraMap_smul F (z a), smul_smul]
    congr 1
    have hza : algebraMap (𝓞 F) F (z a) = (M : F) * e.repr s a := hz a
    rw [hza]
    field_simp
  rw [hs']
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

private theorem submodule_eq_lem_28 (h : AuxNs6812 E Λ N M b) :
    Submodule.span F (submoduleComapDef_5 E Λ : Set E) = ⊤ := by
  set e := linearMapDef_75 h
  have hM : (M : F) ≠ 0 := Nat.cast_ne_zero.mpr h.pos.ne'
  rw [eq_top_iff, ← e.span_eq, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  have hmem : (M : F) • e a ∈ submoduleComapDef_5 E Λ := by
    change ((M : F) • (e a : K)) ∈ Λ
    rw [aux_eq_lem_6175]
    exact h.smul_mem a
  have := Submodule.smul_mem (Submodule.span F (submoduleComapDef_5 E Λ : Set E)) (M : F)⁻¹
    (Submodule.subset_span hmem)
  rwa [smul_smul, inv_mul_cancel₀ hM, one_smul] at this

theorem aux_lem_14362 : ∃ c : ℕ → ℕ → ℕ,
    ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (m M : ℕ) (E : Submodule F K)
      (Λ : Submodule (𝓞 F) K) (N : InfinitePlace F → K → ℝ) (b : Fin m → K), AuxNs6812 E Λ N M b →
      (∀ v s t, N v (s + t) ≤ N v s + N v t) → (∀ v (a : F) s, N v (a • s) = v a * N v s) →
      ∃ (f : Fin m → K) (lam : Fin m → ℝ), AuxStruct253 E Λ N
        (c m (finrank ℚ F) * ((discr F).natAbs : ℝ) ^ c m (finrank ℚ F)) f lam := by
  obtain ⟨c₀, hc₀⟩ := AuxNs3460.aux_sym_1906
  refine ⟨c₀, fun F K _ _ _ _ m M E Λ N b h aux_sym_1264 aux_sym_2955 => ?_⟩
  have : FiniteDimensional F E := Module.Finite.of_basis (linearMapDef_75 h)
  have hm : finrank F E = m := by simpa using Module.finrank_eq_card_basis (linearMapDef_75 h)
  obtain ⟨b', lam, N₀, C, hmem, -, hN₀, hint, hnorm, h_step_40667, h_step_26681, h_step_32698⟩ :=
    hc₀ F E (finsetSumDef_53 h aux_sym_1264 aux_sym_2955) (submoduleComapDef_5 E Λ) (aux_lem_7591 h) (submodule_eq_lem_28 h)
  subst hm
  refine ⟨fun a => (b' a : K), lam, ⟨?_, ?_, fun a => hmem a, ?_, fun v a => hnorm a v, ?_⟩⟩
  · exact b'.linearIndependent.map' E.subtype (Submodule.ker_subtype E)
  · have he : (fun a => (b' a : K)) = E.subtype ∘ b' := rfl
    rw [he, Set.range_comp, Submodule.span_image, b'.span_eq, Submodule.map_subtype_top]
  · refine ⟨N₀, hN₀, h_step_26681, fun s hs => ?_⟩
    set s' : E := ⟨s, h.subset s hs⟩
    have hs' : s' ∈ submoduleComapDef_5 E Λ := hs
    refine ⟨fun a => ⟨(N₀ : F) * b'.repr s' a, hint s' hs' a⟩, ?_⟩
    calc (N₀ : F) • s = (N₀ : F) • (s' : K) := rfl
      _ = _ := by
        conv_lhs => rw [← b'.sum_repr s']
        rw [Submodule.coe_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Submodule.coe_smul, smul_smul]
        rfl
  · intro v x a
    have key := h_step_40667 a v (∑ i, x i • b' i)
    rw [b'.repr_sum_self] at key
    have hsum : ((∑ i, x i • b' i : E) : K) = ∑ i, x i • (b' i : K) := by
      rw [Submodule.coe_sum]
      rfl
    calc v (x a) * lam a ≤ C * N v (∑ i, x i • (b' i : K)) := by rw [← hsum]; exact key
      _ ≤ _ := mul_le_mul_of_nonneg_right h_step_32698 (le_of_place_lem_27 aux_sym_1264 aux_sym_2955 v _)

end aux_sym_5167.aux_sym_3096
