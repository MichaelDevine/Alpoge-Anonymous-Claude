module
public import Proofs.Galois.GaloisNumberFieldAlgHomDefs3
public import Proofs.Measure.MeasureGaloisNumberField100
public import Proofs.Galois.GaloisNumberFieldAlgHom29
public import Proofs.Galois.GaloisNumberFieldAlgHom14
public import Proofs.Measure.MeasureGaloisNumberField73
public import Proofs.Galois.GaloisNumberFieldAlgHomEq10
public import Proofs.Galois.GaloisNumberFieldAlgHomEqZero
public import Proofs.Galois.GaloisNumberFieldNnrealEq3
public import Proofs.Galois.GaloisNumberFieldAlgHom16

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_10207.AuxNs316
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem alg_hom_dist_le_lem_2 (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : AuxNs1686 L) (cp : FinsetStruct w.toExt) (p₀ : aux_sym_360 L)
    (S : AuxNs2966 w.toAuxStruct6 cp p₀) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5829 : ℕ → (L ≃ₐ[ℚ] L)) (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065) (m : ℕ)
    (C : AuxNs6553 g m G.n aux_sym_5829 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (aux_sym_2847 : ℕ) (B : ℝ) (ℛ : AuxNs205 w sc aux_sym_2847 B),
    1 ≤ m → m ≤ sc.n → numberFieldAlgHomZmodDef c₀ w S → AlgHomLogCardStruct w G c (AuxStruct286.depth sc m) g p₀ aux_sym_5829 →
    (∀ r ≤ G.n, AuxNs5212 w sc aux_sym_2847 B m (C.aux_sym_8338 r)) →
    (∀ k < G.n, aux_sym_7570 w sc m (G.aux_sym_10933 k) ∧ aux_sym_7570 w sc m (G.M k)) →
      dist (S.aux_sym_344 (g.β.toNNReal • finsetDef_392 ℛ G C.aux_sym_8338)) (S.aux_sym_344 (g.β.toNNReal • finsetDef_332 ℛ G C.aux_sym_8338)) ≤
        G.n * g.β / sc.T := by
  obtain ⟨c, hc⟩ := AuxNs4043.alg_hom_dist_eq_zero_lem_2 (L := L) c₀
  refine ⟨c, fun w cp p₀ S sc g aux_sym_5829 G m C aux_sym_2847 B ℛ hm1 hmn hR hF hT hA => ?_⟩
  exact (AuxNs4043.dist_eq_zero_of_alg_hom_lem_2 c w cp p₀ S sc g aux_sym_5829 G m C aux_sym_2847 B ℛ hm1 hmn hF hT hA).1
    fun k hk => (hc w cp p₀ S sc g aux_sym_5829 G m C aux_sym_2847 B ℛ hm1 hmn hR hF hT hA k hk).1

theorem alg_hom_dist_le_lem (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : AuxNs1686 L) (cp : FinsetStruct w.toExt) (p₀ : aux_sym_360 L)
    (S : AuxNs2966 w.toAuxStruct6 cp p₀) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5829 : ℕ → (L ≃ₐ[ℚ] L)) (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065) (m : ℕ)
    (C : AuxNs6553 g m G.n aux_sym_5829 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (aux_sym_2847 : ℕ) (B : ℝ) (ℛ : AuxNs205 w sc aux_sym_2847 B),
    1 ≤ m → m ≤ sc.n → numberFieldAlgHomZmodDef c₀ w S → AlgHomLogCardStruct w G c (AuxStruct286.depth sc m) g p₀ aux_sym_5829 →
    (∀ r ≤ G.n, AuxNs5212 w sc aux_sym_2847 B m (C.aux_sym_8338 r)) →
    (∀ k < G.n, aux_sym_7570 w sc m (G.aux_sym_10933 k) ∧ aux_sym_7570 w sc m (G.M k)) →
    ∀ aux_sym_9292 : aux_sym_1797 → aux_sym_8728 w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (aux_sym_9292 = G.R ∨ ∃ j < G.N, aux_sym_9292 = G.aux_sym_491 j) →
    ∀ γ : auxDef_4947, (∀ k < G.n, aux_decl_574 γ (G.X k) = w.auxDef_6287 1 (G.X k) fun o => G.finsetDef_11 k * w.algHomDef_175 1 aux_sym_9292 o) →
      dist (S.aux_sym_344 (g.β.toNNReal • (γ • finsetDef_332 ℛ G C.aux_sym_8338))) (S.aux_sym_344 (g.β.toNNReal • finsetDef_332 ℛ G C.aux_sym_8338)) ≤
        2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
  obtain ⟨c, hc⟩ := AuxNs4043.alg_hom_dist_eq_zero_lem_2 (L := L) c₀
  refine ⟨c, fun w cp p₀ S sc g aux_sym_5829 G m C aux_sym_2847 B ℛ hm1 hmn hR hF hT hA aux_sym_9292 h_step_37551 γ hγ => ?_⟩
  classical
  rcases Nat.eq_zero_or_pos G.n with aux_sym_1930 | hnpos
  · have h0 : finsetDef_332 ℛ G C.aux_sym_8338 = 0 := by simp [finsetDef_332, aux_sym_1930, aux_sym_4518]
    rw [h0, aux_sym_9332]
    simp [aux_sym_1930]
  have aux_sym_10091 : ∀ {s : Finset ℕ} {u u' : ℕ → w.W.M.F}, (∀ j ∈ s, u j = u' j) → aux_sym_4518 s u = aux_sym_4518 s u' := by
    intro s u u' h
    unfold aux_sym_4518
    rw [List.map_congr_left fun j hj => h j (Finset.mem_toList.mp hj)]
  obtain ⟨γ₀, h_step_6868, h_step_12288⟩ := AuxNs4043.card_le_lem_422 w G aux_sym_9292 h_step_37551
  let ν : w.W.M.F → S.X := fun y => S.aux_sym_344 (g.β.toNNReal • y)
  have h_step_39722 : ∀ (h : auxDef_4947) (y : w.W.M.F), ν (h • y) = h • ν y := by
    intro h y
    show S.aux_sym_344 (g.β.toNNReal • h • y) = h • S.aux_sym_344 (g.β.toNNReal • y)
    rw [AuxStruct53.aux_eq_lem_22, ← AuxStruct53.eq_of_nnreal_lem_290]
    exact aux_sym_10207.AuxNs2966.aux_sym_3378 S h (g.β.toNNReal • y)
  let x₀ := finsetDef_332 ℛ G C.aux_sym_8338
  let S₀ := AuxNs4043.finsetDef_205 ℛ G C.aux_sym_8338 G.aux_sym_10933 (G.small (AuxNs4043.auxDef_9061 w 0 aux_sym_9292)) 0
  let S₁ := AuxNs4043.finsetDef_205 ℛ G C.aux_sym_8338 G.aux_sym_10933 (G.small (AuxNs4043.auxDef_9061 w 1 aux_sym_9292)) 0
  let P₁ := aux_sym_4518 (Finset.range G.n) fun j => ℛ.aux_sym_3555 (C.aux_sym_8338 (G.n - j)) (G.aux_sym_10933 j) (aux_decl_574 γ₀ (aux_decl_574 γ (G.X j)))
  have h_step_473 : G.small (AuxNs4043.auxDef_9061 w 0 aux_sym_9292) = G.small (fun _ => 0) := by
    congr 1
    funext o
    simp [AuxNs4043.auxDef_9061]
  have h_step_32598 : ∀ j < G.n, AuxNs5212 w sc aux_sym_2847 B m (C.aux_sym_8338 (G.n - j)) := fun j _ => hT _ (Nat.sub_le _ _)
  have h_step_11691 : γ₀ • x₀ = S₀ := by
    show γ₀ • aux_sym_4518 _ _ = AuxNs4043.finsetDef_205 ℛ G C.aux_sym_8338 G.aux_sym_10933 (G.small (AuxNs4043.auxDef_9061 w 0 aux_sym_9292)) 0
    rw [eq_of_finset_lem_52, AuxNs4043.finset_eq_lem_60]
    refine aux_sym_10091 fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [ℛ.eqv (h_step_32598 j hj') (hA j hj').1 γ₀ (G.X j) (G.aux_lem_17867 hj'), h_step_6868 j hj', h_step_473]
  have hP₁ : γ₀ • γ • x₀ = P₁ := by
    show γ₀ • γ • aux_sym_4518 _ _ = _
    rw [eq_of_finset_lem_52, eq_of_finset_lem_52]
    refine aux_sym_10091 fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have hu := G.aux_lem_17867 hj'
    rw [ℛ.eqv (h_step_32598 j hj') (hA j hj').1 γ (G.X j) hu, ℛ.eqv (h_step_32598 j hj') (hA j hj').1 γ₀ _ (hu.aux_decl_574 γ)]
  have iso : dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := by
    rw [← hP₁, ← h_step_11691, h_step_39722 γ₀ (γ • x₀), h_step_39722 γ₀ x₀]
    exact ((S.aux_sym_2198.aux_lem_24831 γ₀).dist_eq _ _).symm
  have h_step_41736 : ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
      dist (ν (AuxNs4043.finsetDef_205 ℛ G C.aux_sym_8338 G.aux_sym_10933 (G.small (AuxNs4043.auxDef_9061 w c' aux_sym_9292)) 0)) (ν x₀) ≤
        G.n * g.β / sc.T := by
    intro c' hc'
    exact (AuxNs4043.dist_eq_zero_of_alg_hom_lem_2 c w cp p₀ S sc g aux_sym_5829 G m C aux_sym_2847 B ℛ hm1 hmn hF hT hA).2 aux_sym_9292 h_step_37551 c' hc'
      fun k hk => (hc w cp p₀ S sc g aux_sym_5829 G m C aux_sym_2847 B ℛ hm1 hmn hR hF hT hA k hk).2 aux_sym_9292 h_step_37551 c' hc'
  have h_step_13830 : dist (ν P₁) (ν S₁) ≤ g.β * (20 * sc.e) :=
    AuxNs4043.dist_finset_le_of_alg_hom_lem c w cp p₀ S sc g aux_sym_5829 G m C aux_sym_2847 B ℛ hm1 hmn hF hT hA hnpos aux_sym_9292 h_step_37551 γ γ₀ hγ h_step_12288
  have h1 := h_step_41736 1 (Or.inr rfl)
  have h0 := h_step_41736 0 (Or.inl rfl)
  have hn1 : (1 : ℝ) ≤ G.n := by exact_mod_cast hnpos
  have he : 0 ≤ sc.e := sc.aux_sym_1729.le
  have h_step_8065 : 0 ≤ g.β := g.fld_2271.le
  calc dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := iso
    _ ≤ dist (ν P₁) (ν S₁) + dist (ν S₁) (ν x₀) + dist (ν x₀) (ν S₀) := dist_triangle4 _ _ _ _
    _ ≤ g.β * (20 * sc.e) + G.n * g.β / sc.T + G.n * g.β / sc.T := by
        rw [dist_comm (ν x₀) (ν S₀)]
        exact add_le_add (add_le_add h_step_13830 h1) h0
    _ ≤ 2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
        have : g.β * (20 * sc.e) ≤ 20 * G.n * sc.e * g.β := by nlinarith [mul_nonneg he h_step_8065]
        have e2 : 2 * G.n * g.β / sc.T = G.n * g.β / sc.T + G.n * g.β / sc.T := by ring
        linarith

end aux_sym_10207.AuxNs316
