module
public import Proofs.NumberField.NumberFieldPoly3
public import Proofs.NumberField.NumberFieldPolySubmoduleIff
public import Proofs.NumberField.NumberFieldPolySubmoduleDefs

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.V.aux_sym_7037 NumberField Polynomial aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

private theorem aux_le_lem_5417 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g k i b : ℕ} (hgb : g ≤ G^[i] b) (hk : k ≤ G^[i] b) :
    8 * g - 8 ≤ G^[i + 5] b ∧ k * (8 * g - 8) ≤ G^[i + 5] b ∧ k * (8 * g - 8) ^ 2 ≤ G^[i + 5] b ∧
      (k * (8 * g - 8) ^ 2 + 1) * (8 * g - 8) ≤ G^[i + 7] b := by
  have h_step_21241 : 8 * g ≤ G^[i + 3] b := hG.aux_sym_351 (hG.aux_le_lem_107 (by norm_num)) (hG.up hgb (by omega))
  have h_step_46257 : 8 * g - 8 ≤ G^[i + 3] b := hG.aux_lem_490 h_step_21241
  have h_step_3248 : k * (8 * g - 8) ≤ G^[i + 4] b := hG.aux_sym_351 (hG.up hk (by omega)) h_step_46257
  have hsq : (8 * g - 8) ^ 2 ≤ G^[i + 4] b := hG.aux_sym_32 h_step_46257 (hG.aux_le_lem_107 (i := i + 1) (by norm_num))
  have aux_sym_11025 : k * (8 * g - 8) ^ 2 ≤ G^[i + 5] b := hG.aux_sym_351 (hG.up hk (by omega)) hsq
  have h1 : k * (8 * g - 8) ^ 2 + 1 ≤ G^[i + 6] b := hG.aux_le_lem_105 aux_sym_11025
  exact ⟨hG.up h_step_46257 (by omega), hG.up h_step_3248 (by omega), aux_sym_11025, hG.aux_sym_351 h1 (hG.up h_step_46257 (by omega))⟩

private theorem of_number_field_lem_46 {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K]
    {J : ℝ} {x y u v : K} {G : ℕ → ℕ} (hG : aux_sym_8606 G) {m b D n : ℕ}
    (hu : AuxNs4991 F J x y (G^[m] b) u) (aux_sym_6589 : AuxNs4991 F J x y (G^[m] b) v)
    (hD : D ≤ G^[m] b) (hn : n ≤ G^[m] b) (t : Fin (D + 1) × Fin n) :
    AuxNs4991 F J x y (G^[m + 2] b) (auxDef_1064 D n u v t) := by
  unfold auxDef_1064
  split_ifs
  · exact AuxNs4991.mul hG (AuxNs4991.pow hG hu ((Nat.lt_succ_iff.1 t.1.isLt).trans hD))
      (AuxNs4991.pow hG aux_sym_6589 (t.2.isLt.le.trans hn))
  · exact AuxNs4991.aux_sym_256

namespace aux_sym_2482

variable {g d c : ℕ} {X : aux_sym_2482 g d} {J : ℝ} {e : Fin (aux_sym_8316 g d) → X.K}
  {la : Fin 3 → Fin (aux_sym_8316 g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}

theorem AuxNs5980.sum_lem_5 (hG : aux_sym_8606 G) {ι : Type*} [Fintype ι] {k : ℕ} {t : ι → X.F} {f : ι → X.K}
    (hι : Nat.card ι ≤ G^[i] b) (ht : ∀ a, (auxDef_6454 X.F J).size (t a) ≤ G^[i] b)
    (hf : ∀ a, X.AuxNs5980 J e la k (G^[i] b) (f a)) :
    X.AuxNs5980 J e la k (G^[i + 2] b) (∑ a, t a • f a) := by
  refine ⟨Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hf a).mem, ?_⟩
  rw [Finset.sum_div]
  simp only [smul_div_assoc]
  exact AuxNs4991.sum_lem_5 hG hι ht fun a => (hf a).small

variable (hG : aux_sym_8606 G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.AuxStruct J e)
  (hE : X.AuxNs6201 e la E)
include hG hg hgb hd hc he hE

theorem AuxNs6201.of_poly_lem_287 {la' : Fin 3 → Fin (aux_sym_8316 g d) → Fin (c + 1)} {E' : X.F[X][Y]}
    (h_step_42058 : X.AuxNs6201 e la' E') {k : ℕ} (hk : k ≤ G^[i] b) (t : auxDef_12929 g k) :
    AuxNs4991 X.F J (auxDef_2065 (auxDef_11738 e la)) (auxDef_13601 (auxDef_11738 e la)) (G^[i + 106] b)
      (polyDef_43 e la la' E E' k t) := by
  obtain ⟨h_step_21241, h_step_3248, aux_sym_11025, -⟩ := aux_le_lem_5417 hG hgb hk
  rcases t with t | t
  · have hx : AuxNs4991 X.F J (auxDef_2065 (auxDef_11738 e la)) (auxDef_13601 (auxDef_11738 e la)) (G^[i + 5] b)
        (auxDef_2065 (auxDef_11738 e la)) := AuxNs4991.left hG (i := i + 4)
    have hy : AuxNs4991 X.F J (auxDef_2065 (auxDef_11738 e la)) (auxDef_13601 (auxDef_11738 e la)) (G^[i + 5] b)
        (auxDef_13601 (auxDef_11738 e la)) := AuxNs4991.right hG (i := i + 4)
    have hm := of_number_field_lem_46 hG hx hy aux_sym_11025 h_step_21241 t
    have hP : (auxDef_6454 X.F J).aux_sym_3472.size (derivative E) ≤ G^[i + 34] b :=
      (auxDef_6454 X.F J).aux_decl_80.aux_sym_3250 hG (AuxNs6201.aux_le_lem_3743 hG hg hgb hd hc he hE)
    have hq : AuxNs4991 X.F J (auxDef_2065 (auxDef_11738 e la)) (auxDef_13601 (auxDef_11738 e la)) (G^[i + 34] b)
        (aevalAeval (auxDef_2065 (auxDef_11738 e la)) (auxDef_13601 (auxDef_11738 e la)) (derivative E)) := AuxNs4991.eval hP
    have hq' := AuxNs4991.pow hG hq (hG.up h_step_3248 (by omega))
    have hm' : AuxNs4991 X.F J (auxDef_2065 (auxDef_11738 e la)) (auxDef_13601 (auxDef_11738 e la)) (G^[i + 34 + 1] b)
        (auxDef_1064 _ _ (auxDef_2065 (auxDef_11738 e la)) (auxDef_13601 (auxDef_11738 e la)) t) :=
      hm.mono (hG.aux_sym_3857 (by omega) le_rfl)
    have aux_sym_2075 := AuxNs4991.aux_decl_448 hG hm' hq'
    simp only [polyDef_43, Sum.elim_inl]
    exact aux_sym_2075.mono (hG.aux_sym_3857 (by omega) le_rfl)
  · have hx := AuxNs6201.aux_lem_25619 hG hg hgb hd hc he hE hc la'
    have hy := AuxNs6201.aux_lem_5648 hG hg hgb hd hc he hE hc la'
    have hm := of_number_field_lem_46 hG hx hy (hG.up aux_sym_11025 (by omega)) (hG.up h_step_21241 (by omega)) t
    have hr := AuxNs6201.aux_lem_23320 hG hg hgb hd hc he hE hc la'
    have hr' := AuxNs4991.pow hG hr (hG.up hk (by omega))
    have hP : (auxDef_6454 X.F J).aux_sym_3472.size (derivative E') ≤ G^[i + 74] b :=
      hG.up ((auxDef_6454 X.F J).aux_decl_80.aux_sym_3250 hG (AuxNs6201.aux_le_lem_3743 hG hg hgb hd hc he h_step_42058)) (by omega)
    have hq := AuxNs4991.poly_lem_2 hG hx hy hP
    have hq' := AuxNs4991.pow hG hq (hG.up h_step_3248 (by omega))
    have hm' : AuxNs4991 X.F J (auxDef_2065 (auxDef_11738 e la)) (auxDef_13601 (auxDef_11738 e la)) (G^[i + 100 + 1] b)
        (auxDef_1064 _ _ (auxDef_2065 (auxDef_11738 e la')) (auxDef_13601 (auxDef_11738 e la')) t) :=
      hm.mono (hG.aux_sym_3857 (by omega) le_rfl)
    have h_step_37784 := AuxNs4991.mul hG hm' hr'
    have hq'' : AuxNs4991 X.F J (auxDef_2065 (auxDef_11738 e la)) (auxDef_13601 (auxDef_11738 e la)) (G^[i + 101 + 1] b)
        ((Polynomial.aevalAeval (auxDef_2065 (auxDef_11738 e la')) (auxDef_13601 (auxDef_11738 e la')) (derivative E')) ^
          (k * (8 * g - 8))) := hq'.mono (hG.aux_sym_3857 (by omega) le_rfl)
    have aux_sym_2075 := AuxNs4991.aux_decl_448 hG h_step_37784 hq''
    simp only [polyDef_43, Sum.elim_inr]
    exact (AuxNs4991.aux_sym_191 aux_sym_2075).mono (hG.aux_sym_3857 (by omega) le_rfl)

theorem AuxNs6201.submodule_lin_indep_eq_of_poly_lem {la' : Fin 3 → Fin (aux_sym_8316 g d) → Fin (c + 1)} {E' : X.F[X][Y]}
    (h_step_42058 : X.AuxNs6201 e la' E') (hcov : X.AuxNs295 e la la' E E') {k : ℕ} (hk₂ : 2 ≤ k) (hk : k ≤ G^[i] b) :
    ∃ f : Fin ((2 * k - 1) * (g - 1)) → X.K, (∀ a, X.AuxNs5980 J e la k (G^[i + 140] b) (f a)) ∧
      LinearIndependent X.F f ∧ Submodule.span X.F (Set.range f) = X.aux_sym_4787 k := by
  obtain ⟨-, -, -, hcard⟩ := aux_le_lem_5417 hG hgb hk
  have hf := fun t => AuxNs6201.of_poly_lem_287 hG hg hgb hd hc he hE h_step_42058 hk t
  have h_step_47734 : (auxDef_6454 X.F J).aux_sym_3472.size E ≤ G^[i + 106] b :=
    hG.up (AuxNs6201.aux_le_lem_3743 hG hg hgb hd hc he hE) (by omega)
  have h_step_24792 : Nat.card (auxDef_12929 g k) ≤ G^[i + 106] b := by
    rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact hG.up (hG.aux_sym_266 hcard hcard) (by omega)
  obtain ⟨z, hz, hrel⟩ := AuxNs2547.submodule_sum_iff_of_card_lem hG hE.aux_lem_11925 h_step_47734
    (u := polyDef_43 e la la' E E' k) h_step_24792 hf
  have hα : Nat.card (Fin (k * (8 * g - 8) ^ 2 + 1) × Fin (8 * g - 8)) ≤ G^[i + 106 + 22] b := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hG.up hcard (by omega)
  have hw : ∀ a, AuxNs4991 X.F J (auxDef_2065 (auxDef_11738 e la)) (auxDef_13601 (auxDef_11738 e la)) (G^[i + 106 + 22 + 2] b)
      (∑ t, z a (Sum.inl t) • polyDef_43 e la la' E E' k (Sum.inl t)) := fun a =>
    AuxNs4991.sum_lem_5 hG hα (fun t => hz a (Sum.inl t))
      fun t => (hf (Sum.inl t)).mono (hG.aux_sym_3857 (by omega) le_rfl)
  set u : auxDef_12929 g k → X.K := fun a => (∑ t, z a (Sum.inl t) • polyDef_43 e la la' E E' k (Sum.inl t)) *
    aux_sym_1376 X.F X.x (auxDef_2065 (auxDef_11738 e la)) ^ k with hu
  have h_step_20283 : Submodule.span X.F (Set.range u) = X.aux_sym_4787 k := submodule_sum_eq_lem hg hE h_step_42058 hcov (by omega) z hrel
  obtain ⟨aux_sym_4195, hli, aux_sym_2720⟩ := submodule_lin_indep_eq_of_finrank_lem u (r := (2 * k - 1) * (g - 1)) (by
    rw [h_step_20283, finrank_eq_lem_76 (hx := X.transcendental) (hn := hk₂) (hg := by rw [X.aux_sym_9579]; exact hg),
      X.aux_sym_9579])
  have hD : aux_sym_1376 X.F X.x (auxDef_2065 (auxDef_11738 e la)) ^ k ≠ 0 := pow_ne_zero _ hE.aux_sym_356.2.2
  refine ⟨u ∘ aux_sym_4195, fun a => ⟨?_, ?_⟩, hli, aux_sym_2720.trans h_step_20283⟩
  · rw [← h_step_20283, ← aux_sym_2720]
    exact Submodule.subset_span ⟨a, rfl⟩
  · simp only [Function.comp_apply, hu, mul_div_cancel_right₀ _ hD]
    exact (hw (aux_sym_4195 a)).mono (hG.aux_sym_3857 (by omega) le_rfl)

end aux_sym_2482

end aux_sym_5167.aux_sym_3096
