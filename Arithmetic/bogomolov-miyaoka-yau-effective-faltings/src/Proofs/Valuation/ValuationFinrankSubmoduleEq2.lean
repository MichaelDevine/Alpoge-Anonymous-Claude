import Proofs.Galois.GaloisIntermediateFieldValuation6
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.ValuationFinrankNs

open Module
open scoped NNReal

section Linear

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']

theorem finrank_submodule_eq_lem_9 (h : V →ₗ[Ω] V') (W : Submodule Ω V) [FiniteDimensional Ω W] :
    finrank Ω (W.map h) + finrank Ω (W ⊓ LinearMap.ker h : Submodule Ω V) = finrank Ω W := by
  have h1 := (h.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
  have h2 : (LinearMap.ker h).comap W.subtype = (W ⊓ LinearMap.ker h).comap W.subtype := by
    ext x
    simp
  rw [h2, LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe inf_le_left)] at h1
  exact h1

theorem lt_of_valuation_submodule_lem_2 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {W : Submodule Ω V} (h : AuxNs420 b ν W) {v : V}
    (aux_sym_6589 : v ∈ W) (h0 : v ≠ 0) : 0 < ν v := by
  obtain ⟨r, e, hs, he⟩ := h
  obtain ⟨a, rfl⟩ := AuxNs3290.aux_sym_143 v (by rw [hs]; exact aux_sym_6589)
  rw [he, pos_iff_ne_zero]
  intro hz
  apply h0
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := (Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ i)).trans hz.le
  rw [(Valuation.zero_iff b).mp (le_antisymm hi (by positivity)), zero_smul]

theorem aux_le_lem_3150 (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V) {v : V} (aux_sym_6589 : v ∈ W) :
    aux_decl_310 ν f W (f v) ≤ ν v :=
  csInf_le (OrderBot.bddBelow _) ⟨v, aux_sym_6589, rfl, rfl⟩

theorem aux_eq_lem_12849 (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') {W Y : Submodule Ω V} (hY : Y ≤ W)
    {X : Submodule Ω V'} (hYX : ∀ v ∈ W, f v ∈ X → v ∈ Y) {y : V'} (hy : y ∈ X) :
    aux_decl_310 ν f W y = aux_decl_310 ν f Y y := by
  unfold aux_decl_310
  congr 1
  ext s
  constructor
  · rintro ⟨v, aux_sym_6589, hfv, rfl⟩
    exact ⟨v, hYX v aux_sym_6589 (hfv ▸ hy), hfv, rfl⟩
  · rintro ⟨v, aux_sym_6589, hfv, rfl⟩
    exact ⟨v, hY aux_sym_6589, hfv, rfl⟩

end Linear

theorem aux_le_lem_10010 {c F X : ℝ} (hF : 0 ≤ F) (h : ∀ ε : ℝ, 0 < ε → -((c + ε) * F) ≤ X) :
    -(c * F) ≤ X := by
  by_contra hlt
  rw [not_le] at hlt
  have hδ : 0 < -(c * F) - X := by linarith
  have h1 := h ((-(c * F) - X) / (F + 1)) (by positivity)
  have h2 : (-(c * F) - X) / (F + 1) * F < -(c * F) - X := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

section auxDef_12271

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem of_submodule_nnreal_lem_4 {V : Type} [AddCommGroup V] [Module Ω V] {ν : aux_sym_3292 L t → V → ℝ≥0}
    {W : Submodule Ω V} (h : AuxNs1126 ν W) : FiniteDimensional Ω W := by
  obtain ⟨-, N, r, e, hs, -, -⟩ := h
  rw [← hs]
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem submodule_eq_zero_of_nnreal_lem (hM : auxDef_5672) (hb : AuxNs311 L t) {V : Type} [AddCommGroup V] [Module Ω V]
    (ν : aux_sym_3292 L t → V → ℝ≥0) : aux_sym_2348 ν (⊥ : Submodule Ω V) = 0 := by
  have h := ((hM L Ω t hb).product 1 one_ne_zero).2
  have h1 : (fun b : aux_sym_3292 L t => aux_sym_6360 (b.1 1)) = fun _ => (0 : ℝ) := by
    funext b
    simp [aux_sym_6360]
  have h2 : (fun b : aux_sym_3292 L t => aux_sym_6360 (aux_sym_10069 Ω (ν b) (aux_sym_363 (⊥ : Submodule Ω V)))) = fun _ => 0 := by
    funext b
    have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω V))) := by
      rw [finrank_bot]
      infer_instance
    simp [aux_sym_10069, aux_sym_6360]
  unfold aux_sym_2348
  rw [h2]
  rw [h1] at h
  exact h

theorem finrank_eq_of_submodule_nnreal_lem (hQ : submoduleLinearMapNnrealDef_2) (hb : AuxNs311 L t) {V : Type} [AddCommGroup V] [Module Ω V]
    (ν : aux_sym_3292 L t → V → ℝ≥0) {U S : Submodule Ω V} (hU : AuxNs1126 ν U) (hS : S ≤ U) :
    AuxNs1126 (fun b => aux_decl_310 (ν b) S.mkQ U) (U.map S.mkQ) ∧
      aux_sym_2348 (fun b => aux_decl_310 (ν b) S.mkQ U) (U.map S.mkQ) = aux_sym_2348 ν U - aux_sym_2348 ν S ∧
      (finrank Ω (U.map S.mkQ) : ℝ) = finrank Ω U - finrank Ω S := by
  have hq := hQ L Ω t hb V (V ⧸ S) V ν S.mkQ U hU
  have hk : U ⊓ LinearMap.ker S.mkQ = S := by
    rw [Submodule.ker_mkQ]
    exact inf_eq_right.mpr hS
  have := of_submodule_nnreal_lem_4 hU
  have hr := finrank_submodule_eq_lem_9 S.mkQ U
  rw [hk] at hq hr
  refine ⟨hq.1, hq.2, ?_⟩
  rw [← hr]
  push_cast
  ring

theorem of_submodule_nnreal_lem_3 (hQ : submoduleLinearMapNnrealDef_2) (hD : submoduleNnrealDef_10) (hb : AuxNs311 L t) {V : Type} [AddCommGroup V]
    [Module Ω V] (ν : aux_sym_3292 L t → V → ℝ≥0) {W S : Submodule Ω V} {a : ℝ} (hW : AuxNs1126 ν W)
    (hS : S ≤ W) (hn : finrankSubmoduleNnrealDef_4 ν W a) : finrankSubmoduleNnrealDef_4 (fun b => aux_decl_310 (ν b) S.mkQ W) (W.map S.mkQ) a := by
  unfold finrankSubmoduleNnrealDef_4
  intro X hX
  have hYW : W ⊓ X.comap S.mkQ ≤ W := inf_le_left
  have h_step_13787 : S ≤ W ⊓ X.comap S.mkQ := by
    refine le_inf hS fun x hx => ?_
    show S.mkQ x ∈ X
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hx]
    exact X.zero_mem
  have hYX : (W ⊓ X.comap S.mkQ).map S.mkQ = X := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      exact inf_le_right
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := hX hx
      exact Submodule.mem_map_of_mem ⟨hw, hx⟩
  have hY : AuxNs1126 ν (W ⊓ X.comap S.mkQ) := hD L Ω t hb V V V ν W _ hW hYW
  obtain ⟨-, h1, d1⟩ := finrank_eq_of_submodule_nnreal_lem hQ hb ν hW hS
  obtain ⟨-, h2, d2⟩ := finrank_eq_of_submodule_nnreal_lem hQ hb ν hY h_step_13787
  have hc : aux_sym_2348 (fun b => aux_decl_310 (ν b) S.mkQ W) X =
      aux_sym_2348 (fun b => aux_decl_310 (ν b) S.mkQ (W ⊓ X.comap S.mkQ)) X :=
    eq_of_submodule_nnreal_lem_2 fun b y hy => aux_eq_lem_12849 (ν b) S.mkQ hYW (fun v aux_sym_6589 hfv => ⟨aux_sym_6589, hfv⟩) hy
  rw [hYX] at h2 d2
  rw [hc, h1, h2, d1, d2]
  have := hn _ hYW
  linarith

theorem finrank_submodule_le_lem_2 (hN : valuationNnrealDef_6) (hM : auxDef_5672) (hD : submoduleNnrealDef_10) (hL : submoduleNnrealDef_4) (hQ : submoduleLinearMapNnrealDef_2)
    (h_step_23605 : finrankSubmoduleLinearMapDef_6) (hS : finrankSubmoduleNnrealDef_2) (hb : AuxNs311 L t) {V' : Type} [AddCommGroup V'] [Module Ω V']
    (ν' : aux_sym_3292 L t → V' → ℝ≥0) (W' : Submodule Ω V') (a a' ε : ℝ) (hε : 0 < ε)
    (hW' : AuxNs1126 ν' W') (hn' : finrankSubmoduleNnrealDef_4 ν' W' a') :
    ∀ (n : ℕ) (V V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V''] [Module Ω V'']
      (ν : aux_sym_3292 L t → V → ℝ≥0) (h_step_47281 : aux_sym_3292 L t → V'' → ℝ≥0) (g : V →ₗ[Ω] V' →ₗ[Ω] V'')
      (W : Submodule Ω V), finrank Ω W = n → AuxNs1126 ν W → finrankSubmoduleNnrealDef_4 ν W a →
      AuxNs1126 h_step_47281 (Submodule.map₂ g W W') →
      (∀ b, ∀ v ∈ W, ∀ v' ∈ W', h_step_47281 b (g v v') ≤ ν b v * ν' b v') →
      -((a + a' + ε) * finrank Ω (Submodule.map₂ g W W')) ≤ aux_sym_2348 h_step_47281 (Submodule.map₂ g W W') := by
  have := of_submodule_nnreal_lem_4 hW'
  intro n
  induction n with
  | zero =>
    intro V V'' _ _ _ _ ν h_step_47281 g W hr hW hn hU hg
    have := of_submodule_nnreal_lem_4 hW
    have : W = ⊥ := Submodule.finrank_eq_zero.mp hr
    subst this
    rw [Submodule.map₂_bot_left, submodule_eq_zero_of_nnreal_lem hM hb, finrank_bot]
    simp
  | succ n ih =>
    intro V V'' _ _ _ _ ν h_step_47281 g W hr hW hn hU hg
    have := of_submodule_nnreal_lem_4 hW
    have h_step_30850 : W ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hr
      exact Nat.succ_ne_zero n hr.symm
    obtain ⟨v, h_step_144, aux_sym_10642, h_step_35170⟩ := hS L Ω t hb V V V ν W ε hW h_step_30850 hε
    have h_step_44231 : -a ≤ aux_sym_2348 ν W / finrank Ω W := by
      have h0 := hn ⊥ bot_le
      rw [submodule_eq_zero_of_nnreal_lem hM hb, finrank_bot] at h0
      have hpos : (0 : ℝ) < finrank Ω W := by
        rw [hr]
        positivity
      rw [le_div_iff₀ hpos]
      push_cast at h0
      linarith
    have h_step_21289 : -a - ε ≤ aux_sym_6081 ν v := by linarith
    have h_step_39203 : W'.map (g v) ≤ Submodule.map₂ g W W' := by
      rw [Submodule.map_le_iff_le_comap]
      intro x hx
      exact Submodule.apply_mem_map₂ g h_step_144 hx
    have hA₁ : AuxNs1126 h_step_47281 (W'.map (g v)) := hD L Ω t hb V'' V'' V'' h_step_47281 _ _ hU h_step_39203
    have h_step_39849 := hL L Ω t hb V V V ν W v hW h_step_144 aux_sym_10642
    have aux_sym_5060 := h_step_23605 L Ω t hb V' V'' V' ν' h_step_47281 (g v) W' (fun b => ν b v) hW' hA₁
      (fun b => lt_of_valuation_submodule_lem_2 (hW.1 b) h_step_144 aux_sym_10642) h_step_39849.1 (fun b v' hv' => hg b v h_step_144 v' hv')
    have hr₁ := finrank_submodule_eq_lem_9 (g v) W'
    have hn₁ := hn' (W' ⊓ LinearMap.ker (g v)) inf_le_left
    have h_step_24199 : -((a + a' + ε) * finrank Ω (W'.map (g v))) ≤ aux_sym_2348 h_step_47281 (W'.map (g v)) := by
      have e1 : (finrank Ω W' : ℝ) - finrank Ω (W' ⊓ LinearMap.ker (g v) : Submodule Ω V') =
          finrank Ω (W'.map (g v)) := by
        rw [← hr₁]
        push_cast
        ring
      rw [e1] at hn₁
      have h_step_51869 : aux_sym_6081 ν v = aux_sym_181 fun b => aux_sym_6360 (ν b v) := rfl
      rw [← h_step_51869] at aux_sym_5060
      have hf : (0 : ℝ) ≤ finrank Ω (W'.map (g v)) := Nat.cast_nonneg _
      nlinarith
    obtain ⟨P, hP⟩ := W'.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype W')
    have h_step_42658 : ∀ v' ∈ W', (P v' : V') = v' := by
      intro v' hv'
      have h1 := LinearMap.congr_fun hP ⟨v', hv'⟩
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at h1
      rw [h1]
    obtain ⟨g', hg'⟩ : ∃ g' : (V ⧸ (Ω ∙ v)) →ₗ[Ω] V' →ₗ[Ω] (V'' ⧸ W'.map (g v)),
        ∀ w v', g' ((Ω ∙ v).mkQ w) v' = (W'.map (g v)).mkQ (g w (P v')) := by
      refine ⟨(Ω ∙ v).liftQ ((g.compl₂ (W'.subtype ∘ₗ P)).compr₂ (W'.map (g v)).mkQ) ?_,
        fun w v' => rfl⟩
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      refine LinearMap.ext fun v' => ?_
      simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
        Submodule.subtype_apply, Submodule.mkQ_apply, LinearMap.zero_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_map_of_mem (P v').2
    have h_step_6111 : ∀ w, ∀ v' ∈ W', g' ((Ω ∙ v).mkQ w) v' = (W'.map (g v)).mkQ (g w v') := by
      intro w v' hv'
      rw [hg', h_step_42658 v' hv']
    have h_step_51800 : Submodule.map₂ g' (W.map (Ω ∙ v).mkQ) W' =
        (Submodule.map₂ g W W').map (W'.map (g v)).mkQ := by
      apply le_antisymm
      · rw [Submodule.map₂_le]
        intro x hx v' hv'
        obtain ⟨w, hw, rfl⟩ := hx
        rw [h_step_6111 w v' hv']
        exact Submodule.mem_map_of_mem (Submodule.apply_mem_map₂ g hw hv')
      · rw [Submodule.map_le_iff_le_comap, Submodule.map₂_le]
        intro w hw v' hv'
        show (W'.map (g v)).mkQ (g w v') ∈ Submodule.map₂ g' (W.map (Ω ∙ v).mkQ) W'
        rw [← h_step_6111 w v' hv']
        exact Submodule.apply_mem_map₂ g' (Submodule.mem_map_of_mem hw) hv'
    have h_step_49971 : Ω ∙ v ≤ W := (Submodule.span_singleton_le_iff_mem v W).mpr h_step_144
    obtain ⟨h_step_45826, -, aux_sym_1609⟩ := finrank_eq_of_submodule_nnreal_lem hQ hb ν hW h_step_49971
    obtain ⟨hAU, h_step_12047, aux_sym_1596⟩ := finrank_eq_of_submodule_nnreal_lem hQ hb h_step_47281 hU h_step_39203
    have h_step_29977 : finrank Ω (W.map (Ω ∙ v).mkQ) = n := by
      have h1 : (finrank Ω (W.map (Ω ∙ v).mkQ) : ℝ) = n := by
        rw [aux_sym_1609, hr, finrank_span_singleton aux_sym_10642]
        push_cast
        ring
      exact_mod_cast h1
    have h_step_581 := of_submodule_nnreal_lem_3 hQ hD hb ν hW h_step_49971 hn
    have hbound : ∀ b, ∀ x ∈ W.map (Ω ∙ v).mkQ, ∀ v' ∈ W',
        aux_decl_310 (h_step_47281 b) (W'.map (g v)).mkQ (Submodule.map₂ g W W') (g' x v') ≤
          aux_decl_310 (ν b) (Ω ∙ v).mkQ W x * ν' b v' := by
      intro b x hx v' hv'
      obtain ⟨w, hw, hfw, h_step_25197⟩ :=
        ((hN Ω V (V ⧸ (Ω ∙ v)) b.1).linear_map_nnreal_fld_2 (ν b) (Ω ∙ v).mkQ W (hW.1 b)).2 x hx
      rw [← h_step_25197, ← hfw, h_step_6111 w v' hv']
      exact (aux_le_lem_3150 _ _ _ (Submodule.apply_mem_map₂ g hw hv')).trans (hg b w hw v' hv')
    rw [← h_step_51800] at hAU h_step_12047 aux_sym_1596
    have h_step_38333 := ih (V ⧸ (Ω ∙ v)) (V'' ⧸ W'.map (g v)) (fun b => aux_decl_310 (ν b) (Ω ∙ v).mkQ W)
      (fun b => aux_decl_310 (h_step_47281 b) (W'.map (g v)).mkQ (Submodule.map₂ g W W')) g'
      (W.map (Ω ∙ v).mkQ) h_step_29977 h_step_45826 h_step_581 hAU hbound
    rw [h_step_12047, aux_sym_1596] at h_step_38333
    linarith

end auxDef_12271

end aux_sym_5167.AuxNs6291.ValuationFinrankNs

namespace aux_sym_5167.AuxNs6291

open Module ValuationFinrankNs

theorem aux_lem_28944 : auxDef_3579 := by
  intro hN hM hD _ hL hQ h_step_23605 _ hS L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' h_step_47281 f W W' a a' hW hW'
    hU hf hn hn'
  unfold finrankSubmoduleNnrealDef_4
  intro U' hU'
  obtain ⟨h_step_37499, h_step_49406, hrq⟩ := finrank_eq_of_submodule_nnreal_lem hQ hb h_step_47281 hU hU'
  rw [Submodule.map_map₂] at h_step_37499 h_step_49406 hrq
  rw [← hrq, ← h_step_49406]
  refine aux_le_lem_10010 (Nat.cast_nonneg _) fun ε hε => ?_
  refine finrank_submodule_le_lem_2 hN hM hD hL hQ h_step_23605 hS hb ν' W' a a' ε hε hW' hn' _ V (V'' ⧸ U') ν _
    (f.compr₂ U'.mkQ) W rfl hW hn h_step_37499 fun b v aux_sym_6589 v' hv' => ?_
  rw [LinearMap.compr₂_apply]
  exact (aux_le_lem_3150 _ _ _ (Submodule.apply_mem_map₂ f aux_sym_6589 hv')).trans (hf b v aux_sym_6589 v' hv')

end aux_sym_5167.AuxNs6291
