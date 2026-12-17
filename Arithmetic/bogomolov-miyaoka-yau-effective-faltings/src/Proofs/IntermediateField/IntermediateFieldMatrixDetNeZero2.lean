import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation29
import Proofs.IntermediateField.IntermediateFieldDerivationFinrankNe

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

theorem matrix_det_ne_zero_lem_12 {k : Type} [Field k] {r : ℕ} {M : Fin r → Fin r → k} (h : ∀ i j, M i j = if i = j then 1 else 0) :
    (Matrix.of M).det ≠ 0 := by
  have : Matrix.of M = 1 := by
    ext i j
    rw [Matrix.of_apply, h, Matrix.one_apply]
  rw [this, Matrix.det_one]
  exact one_ne_zero

theorem aux_lem_33361 : auxDef_953 := by
  intro cl sp aux_sym_1403 I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hl g n₀ n₁ N L z s b X e hf
  obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.mp (hf.mono fun _ h => h.x)
  obtain ⟨⟨l, l'⟩, hle, hx⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic (N, N))).mp
    (hj.mono fun i h => by
      obtain ⟨l, l', h1, h2, h3⟩ := h
      exact (⟨(l, l'), ⟨h1, h2⟩, h3⟩ : ∃ x ∈ Set.Iic (N, N), (X i).x = x.2 + (Φ i (z j) - x.1)⁻¹))
  have hX' : ∀ᶠ i in U, (X i).x = Φ i (l' + (z j - l)⁻¹) := by
    filter_upwards [hx, aux_sym_3469 hl (z j) l l'] with i h1 h2
    rw [h1, h2]
  obtain ⟨D, hD⟩ := cl.aux_sym_4124 k₀ F₀ (l' + (z j - l)⁻¹) fun c hc => by
    obtain ⟨i, h1, h2⟩ := (hX'.and (hl.comm c)).exists
    exact alg_hom_ne_lem_3 (X i) _ (by rw [h1, hc, h2])
  let X₀ : Frame k₀ F₀ := ⟨_, D, hD⟩
  have hX : ∀ᶠ i in U, (X i).x = Φ i X₀.x := hX'
  obtain ⟨σ, hσ⟩ := sp.aux_sym_7738 I U k₀ F₀ k F φ Φ hl
  obtain ⟨i₀, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := (hf.and <| (sp.canon I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.2.and <|
    (sp.aux_sym_1088 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ s b).1.and <| (aux_lem_3395 sp hl hX).and hl.const.aux_sym_256).exists
  have hg : aux_sym_2928 k₀ F₀ = g := a2.symm.trans a1.aux_sym_2928
  have hb : AuxNs364 X₀ b := a3.mp a1.branch
  have mm := (sp.aux_sym_1287 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.1 z
  have key (w : ℕ) : ∃ e₀ : Fin (dim g w) → F₀, w ∈ aux_decl_303 n₀ n₁ → (AuxNs146 X₀ w e₀ ∧
      ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k₀) ∉ Set.range b) ∧
        ∀ i j, aux_sym_7527 X₀ z (J j) (e₀ i) = if i = j then 1 else 0) ∧ ∀ᶠ i in U, ∀ j, e i w j = Φ i (e₀ j) := by
    by_cases hw : w ∈ aux_decl_303 n₀ n₁
    swap
    · exact ⟨0, fun h => absurd h hw⟩
    have h2 := (aux_le_lem_923 a1.low.2.1 a1.low.2.2 hw).1
    have aux_sym_6762 := sp.aux_sym_4531 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ w
    obtain ⟨J, aux_sym_5952, hJ'⟩ := (Ultrafilter.eventually_exists_mem_iff
      (Set.finite_Iic fun _ : Fin (dim g w) => (N, N, N))).mp (hf.mono fun i h => by
        obtain ⟨J, h1, h2⟩ := (h.basis w hw).2
        exact (⟨J, fun j => (h1 j).1, fun j => (h1 j).2, h2⟩ : ∃ J ∈ Set.Iic fun _ : Fin (dim g w) => (N, N, N),
          (∀ j, ((J j).1 : k) ∉ Set.range fun j => φ i (b j)) ∧
            ∀ a j, aux_sym_7527 (X i) (fun j => Φ i (z j)) (J j) (e i w a) = if a = j then 1 else 0))
    have hm := (hf.and hJ').mono fun i h => (aux_sym_1403 k (F i) (X i) s _ h.1.branch (fun j => Φ i (z j)) w _ (e i w)
      (h.1.basis w hw).1).2 J h.2.1 (matrix_det_ne_zero_lem_12 h.2.2)
    obtain ⟨f, hf₀⟩ := (aux_lem_44 sp X₀ hg a1.low.1).2 w h2
    obtain ⟨i₁, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226, aux_sym_3940⟩ := (hJ'.and <| hm.and <|
      (eventually_all.mpr fun j => eventually_iff_of_filter_lem_2 hl.const b (J j).1).and <|
      (aux_sym_6762.2 (hg ▸ a1.low.1) (by omega) _ _ hf₀).and <| hl.const.aux_sym_256.and <|
      (hl.const.det (Matrix.of fun i j => aux_sym_7527 X₀ z (J j) (f i))).and
      (eventually_all.mpr fun a => eventually_all.mpr fun j => mm (J j) (f a))).exists
    have hoff (j) := (aux_sym_5404 j).mp (aux_sym_8407.1 j)
    obtain ⟨⟨e₀, c1, c2⟩, -⟩ := (aux_sym_1403 k₀ F₀ X₀ s b hb z w _ f hf₀).2 J hoff fun h0 => aux_sym_6691.2.1 _ aux_sym_9087 (by
      rw [h0, aux_sym_7089] at aux_sym_4226
      simp only [aux_sym_3940]
      exact aux_sym_4226.symm)
    refine ⟨e₀, fun _ => ⟨⟨c1, J, fun j => ⟨aux_sym_5952 j, hoff j⟩, c2⟩, ?_⟩⟩
    filter_upwards [hf, hJ', hm, eventually_eq_of_filter_lem hl.const, eventually_all.mpr fun a => aux_sym_6762.1 _ (AuxNs146.aux_sym_208 c1 a),
      eventually_all.mpr fun a => eventually_all.mpr fun j => mm (J j) (e₀ a)] with i d1 d2 d3 aux_sym_5663 aux_sym_6133 aux_sym_7310 a
    exact d3.2.2 _ (AuxNs146.aux_sym_208 (d1.basis w hw).1 a) _ (aux_sym_6133 a) fun j => by rw [d2.2, aux_sym_7310, c2, aux_sym_5663]
  choose e₀ he using key
  refine ⟨X₀, e₀, ⟨a1.low, hg, ⟨j, l, l', hle.1, hle.2, rfl⟩, hb, fun i h => a1.ne i (by rw [h, aux_sym_6135]), ⟨?_, a1.aux_sym_3124.2⟩,
    fun w hw => (he w hw).1⟩, hX.and ((eventually_all_finset _).mpr fun w hw => (he w hw).2)⟩
  have := a1.aux_sym_3124.1
  rwa [AuxNs3805, aux_sym_6438] at this

end aux_sym_5167.AuxNs6225.AuxStruct29
