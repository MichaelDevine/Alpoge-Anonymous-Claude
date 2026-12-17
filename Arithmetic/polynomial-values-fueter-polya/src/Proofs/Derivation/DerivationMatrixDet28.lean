module
public import Proofs.Derivation.DerivationMatrixDet20

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.aux_sym_66.AuxNs57
open Module aux_sym_4157 Filter Matrix aux_sym_5167.V.aux_sym_6479.AuxNs370

def matrixDef_69 {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K) (f : Fin r → K) :
    Matrix (Fin r) (Fin r) K :=
  Matrix.of fun a k => v a (f k) / f k

theorem det_ne_zero_of_derivation_ring_hom_lem {K K' : Type} [Field K] [CharZero K] [Field K'] (j : K →+* K') {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (h : aux_sym_7846 v f ≠ 0) : ((matrixDef_69 v f).map j).det ≠ 0 := by
  have e : ((matrixDef_69 v f).map j).det = j (matrixDef_69 v f).det := (RingHom.map_det j _).symm
  rw [e]
  exact (map_ne_zero j).2 h

theorem eq_of_derivation_ring_hom_lem_33 {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] (j : K →+* K') {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (u : Derivation ℚ K' K') (c : Fin r → K')
    (hu : ∀ x, u (j x) = ∑ a, c a * j (v a x)) (f : Fin r → K) (k : Fin r) :
    u (j (f k)) / j (f k) = (c ᵥ* (matrixDef_69 v f).map j) k := by
  simp only [hu, vecMul, dotProduct, Matrix.map_apply, matrixDef_69, Matrix.of_apply, map_div₀, Finset.sum_div,
    mul_div_assoc]

theorem eq_of_derivation_ring_hom_lem_14 {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] (j : K →+* K') {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (u : Derivation ℚ K' K') (c : Fin r → K')
    (hu : ∀ x, u (j x) = ∑ a, c a * j (v a x)) (f : Fin r → K) (h : Fin r → K') :
    aux_sym_6468 (fun k => j (f k)) h u = c ⬝ᵥ ((matrixDef_69 v f).map j *ᵥ h) := by
  rw [dotProduct_mulVec, dotProduct_comm]
  show ∑ k, h k * (u (j (f k)) / j (f k)) = ∑ k, h k * (c ᵥ* (matrixDef_69 v f).map j) k
  exact Finset.sum_congr rfl fun k _ => by rw [eq_of_derivation_ring_hom_lem_33 j v u c hu f k]

theorem eq_of_matrix_det_lem_56 {r : ℕ} (M : Matrix (Fin r) (Fin r) ℚ) (hM : M.det ≠ 0) (c d : Fin r → ℚ)
    (h : ∀ a, ∑ k, c k * M a k = ∑ k, M a k * d k) : c = d := by
  refine sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero hM (funext fun a => ?_))
  have e : ∑ k, M a k * (c k - d k) = ∑ k, c k * M a k - ∑ k, M a k * d k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  show ∑ k, M a k * (c k - d k) = 0
  rw [e, h a, sub_self]

theorem aux_lem_28359 {𝒮 : AuxNs1802} (X : AuxNs1544 𝒮) (S : Finset X.K) :
    ∃ Φ : Finset X.K, X.AuxNs2493 Φ ∧ ∀ f ∈ S, f ≠ 0 → f ∈ Φ := by
  classical
  have hT : ∀ i, X.T i ≠ 0 ∧ X.T i ≠ -1 := by
    intro i
    have h := X.basis.1.transcendental i
    refine ⟨fun h0 => h (h0 ▸ isAlgebraic_zero), fun h1 => h ?_⟩
    rw [h1]
    simpa using isAlgebraic_algebraMap (R := X.κ) (A := X.K) (-1)
  let Φ := (S ∪ Finset.univ.biUnion fun i => ({X.T i, 1 + X.T i, 1 + (X.T i)⁻¹} : Finset X.K)).filter (· ≠ 0)
  refine ⟨Φ, ⟨fun f hf => (Finset.mem_filter.1 hf).2, fun i => ?_⟩,
    fun f hf h0 => Finset.mem_filter.2 ⟨Finset.mem_union_left _ hf, h0⟩⟩
  have mem : ∀ y ∈ ({X.T i, 1 + X.T i, 1 + (X.T i)⁻¹} : Finset X.K), y ≠ 0 → y ∈ Φ := fun y hy h0 =>
    Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hy⟩), h0⟩
  obtain ⟨h0, h1⟩ := hT i
  refine ⟨mem _ (by simp) h0, mem _ (by simp) fun h => h1 (by linear_combination h), mem _ (by simp) fun h => h1 ?_⟩
  field_simp at h
  linear_combination h

end aux_sym_5167.V.aux_sym_6479.aux_sym_66.AuxNs57

namespace aux_sym_5167.V.aux_sym_6479.aux_sym_66
open Module aux_sym_4157 Filter Matrix aux_sym_5167.V.aux_sym_6479.AuxNs370 aux_sym_5167.V.aux_sym_6479.aux_sym_66.AuxNs57

theorem aux_lem_22087 : auxDef_12328 := by
  intro values adjoin aux_sym_8957 aux_sym_2690 aux_sym_6938 aux_sym_5421 𝒮 X Φ r v μ hΦ aux_sym_6589 ⟨θ, hθ, h_step_54498⟩
  classical
  obtain ⟨-, -, -, h_step_5155, -, h_step_29913, -, h_step_1815⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : Fin r → X.K, aux_sym_7846 v f₀ ≠ 0 := by
    obtain ⟨i, hi⟩ := h_step_54498.exists
    obtain ⟨f, -, -, hf, -⟩ := hi none
    exact ⟨f, hf⟩
  have hB₀ := det_ne_zero_of_derivation_ring_hom_lem X.ι v f₀ hf₀
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin r → 𝒮.𝔸.L, (matrixDef_69 v f₀).map X.ι *ᵥ c₀ = θ :=
    ⟨((matrixDef_69 v f₀).map X.ι)⁻¹ *ᵥ θ, by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hB₀), one_mulVec]⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, c₀ i₀ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hθ (by rw [← hc₀, show c₀ = 0 from funext h, mulVec_zero])
  obtain ⟨X', j, g, hj, hg, hgen⟩ := adjoin 𝒮 X (Fin r) fun k => c₀ k / c₀ i₀
  have hg₁ : g i₀ = 1 := X'.ι.injective (by rw [hg, map_one, div_self hi₀])
  have h_step_37913 : c₀ = c₀ i₀ • fun k => X'.ι (g k) := funext fun k => by
    show c₀ k = c₀ i₀ * X'.ι (g k)
    rw [hg]
    field_simp
  have h_step_54322 : ∀ (f : Fin r → X.K) (h : Fin r → X'.K), (matrixDef_69 v f).map X.ι *ᵥ (fun k => X'.ι (h k)) =
      fun a => X'.ι (((matrixDef_69 v f).map j *ᵥ h) a) := by
    intro f h
    funext a
    simp only [mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, hj]
  obtain ⟨W, hW, hsurj, hinv⟩ := aux_sym_8957 𝒮 X X' j r v hj aux_sym_6589.1
  have hA₀ := det_ne_zero_of_derivation_ring_hom_lem j v f₀ hf₀
  have h_step_1037 : ∀ y : Fin r → X'.K, ∃ u ∈ W, ∀ k, u (j (f₀ k)) / j (f₀ k) = y k := by
    intro y
    obtain ⟨u, hu, h_step_54074⟩ := hsurj (y ᵥ* ((matrixDef_69 v f₀).map j)⁻¹)
    refine ⟨u, hu, fun k => ?_⟩
    rw [eq_of_derivation_ring_hom_lem_33 j v u _ h_step_54074, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA₀), vecMul_one]
  have hsep : ∀ u ∈ W, (∀ k, u (j (f₀ k)) / j (f₀ k) = 0 ∧ u (g k) = 0) → u = 0 := by
    intro u hu h
    obtain ⟨-, c, hc⟩ := (hW.mem_iff u).1 hu
    have hc0 : c = 0 := eq_zero_of_vecMul_eq_zero hA₀ (funext fun k => by
      rw [← eq_of_derivation_ring_hom_lem_33 j v u c hc]
      exact (h k).1)
    exact hgen u (fun x => by simp [hc, hc0]) fun k => (h k).2
  obtain ⟨aux_sym_5652, cn, b, h_step_36076, aux_sym_7077, hb, h_step_26873, h_step_5866, aux_sym_5181, aux_sym_4336, h_step_3470, aux_sym_6395⟩ :=
    aux_sym_2690 X'.K (Fin r) W (fun k => j (f₀ k)) g (hinv aux_sym_6589) ⟨i₀, hg₁⟩ h_step_1037 hsep
  have h_step_12634 : ∀ u ∈ W, ∀ x ∈ X'.κ, u x = 0 := fun u hu => ((hW.mem_iff u).1 hu).1
  have h_step_55926 : ∀ x, b x ∈ W := fun x => h_step_26873 ▸ Submodule.subset_span ⟨x, rfl⟩
  let e := Fintype.equivFin ((Fin aux_sym_5652 ⊕ Fin cn) ⊕ Unit)
  have h_step_27437 : Submodule.span X'.K (Set.range fun a => b (e.symm a)) = W := by
    rw [← h_step_26873]
    exact congrArg _ (e.symm.surjective.range_comp b)
  have h_step_51927 : X'.AuxNs670 fun a => b (e.symm a) := ⟨fun a => h_step_12634 _ (h_step_55926 _), hb.comp _ e.symm.injective⟩
  obtain ⟨good, h_step_52168⟩ : ∃ good : Finset (Fin r → Φ), ∀ F, F ∈ good ↔ aux_sym_7846 v (fun k => (F k : X.K)) ≠ 0 :=
    ⟨Finset.univ.filter fun F => aux_sym_7846 v (fun k => (F k : X.K)) ≠ 0, fun F => by simp⟩
  obtain ⟨aux_sym_10862, aux_sym_3576⟩ : ∃ aux_sym_10862 : (Fin r → Φ) → Fin r → X'.K, ∀ F ∈ good,
      (matrixDef_69 v fun k => (F k : X.K)).map j *ᵥ aux_sym_10862 F = (matrixDef_69 v f₀).map j *ᵥ g :=
    ⟨fun F => ((matrixDef_69 v fun k => (F k : X.K)).map j)⁻¹ *ᵥ ((matrixDef_69 v f₀).map j *ᵥ g), fun F hF => by
      dsimp only
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_ne_zero_of_derivation_ring_hom_lem j v _ ((h_step_52168 F).1 hF))),
        one_mulVec]⟩
  obtain ⟨𝒯, h_step_12787⟩ : ∃ 𝒯 : Finset ((Fin r → X'.K) × (Fin r → X'.K)),
      ∀ p, p ∈ 𝒯 ↔ ∃ F ∈ good, ((fun k => j (F k : X.K)), aux_sym_10862 F) = p := ⟨good.image _, fun p => Finset.mem_image⟩
  obtain ⟨Φ', h_step_43071, hsub⟩ := aux_lem_28359 X' (Φ.image j ∪ 𝒯.biUnion fun p =>
    Finset.univ.biUnion fun kl : Fin r × Fin r => {p.2 kl.1 / p.2 kl.2, 1 + p.2 kl.1 / p.2 kl.2})
  have h_step_23682 : ∀ f ∈ Φ, j f ∈ Φ' := fun f hf =>
    hsub _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)) ((map_ne_zero j).2 (hΦ.1 f hf))
  have h_step_20406 : ∀ p ∈ 𝒯, (∀ x, aux_sym_6468 p.1 p.2 (b x) = aux_sym_6468 (fun k => j (f₀ k)) g (b x)) ∧ ∀ k l,
      (p.2 k / p.2 l = 0 ∨ p.2 k / p.2 l ∈ Φ') ∧ (1 + p.2 k / p.2 l = 0 ∨ 1 + p.2 k / p.2 l ∈ Φ') := by
    intro p hp
    refine ⟨fun x => ?_, fun k l => ?_⟩
    · obtain ⟨F, hF, rfl⟩ := (h_step_12787 p).1 hp
      obtain ⟨-, c, hc⟩ := (hW.mem_iff (b x)).1 (h_step_55926 x)
      exact (eq_of_derivation_ring_hom_lem_14 j v (b x) c hc _ (aux_sym_10862 F)).trans
        ((congrArg (c ⬝ᵥ ·) (aux_sym_3576 F hF)).trans (eq_of_derivation_ring_hom_lem_14 j v (b x) c hc f₀ g).symm)
    · have mem : ∀ y ∈ ({p.2 k / p.2 l, 1 + p.2 k / p.2 l} : Finset X'.K), y = 0 ∨ y ∈ Φ' := fun y hy =>
        or_iff_not_imp_left.2 (hsub y (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨p, hp, Finset.mem_biUnion.2 ⟨(k, l), Finset.mem_univ _, hy⟩⟩)))
      exact ⟨mem _ (by simp), mem _ (by simp)⟩
  have h_step_53332 : ∀ᶠ i in 𝒮.U, ∀ F ∈ good, (∀ a, 𝒮.𝔸.val i (θ a) = ∑ k,
      𝒮.𝔸.val i (((matrixDef_69 v fun k => (F k : X.K)).map X.ι) a k) * 𝒮.𝔸.val i (c₀ i₀ * X'.ι (aux_sym_10862 F k))) ∧
      ((((matrixDef_69 v fun k => (F k : X.K)).map X.ι).map (𝒮.𝔸.val i)).det ≠ 0) := by
    refine (Filter.eventually_all_finset good).2 fun F hF => ?_
    have h_step_46592 : θ = (matrixDef_69 v fun k => (F k : X.K)).map X.ι *ᵥ (c₀ i₀ • fun k => X'.ι (aux_sym_10862 F k)) :=
      calc θ = (matrixDef_69 v f₀).map X.ι *ᵥ c₀ := hc₀.symm
        _ = (matrixDef_69 v f₀).map X.ι *ᵥ (c₀ i₀ • fun k => X'.ι (g k)) := congrArg _ h_step_37913
        _ = _ := by rw [mulVec_smul, mulVec_smul, h_step_54322, h_step_54322, aux_sym_3576 F hF]
    obtain ⟨B, hB⟩ : ∃ B, B = (matrixDef_69 v fun k => (F k : X.K)).map X.ι := ⟨_, rfl⟩
    rw [← hB] at h_step_46592 ⊢
    have aux_sym_9408 : B.det ≠ 0 := hB ▸ det_ne_zero_of_derivation_ring_hom_lem X.ι v _ ((h_step_52168 F).1 hF)
    have aux_sym_9832 : ∀ᶠ i in 𝒮.U, ∀ a, 𝒮.𝔸.val i (∑ k, B a k * (c₀ i₀ * X'.ι (aux_sym_10862 F k))) =
        ∑ k, 𝒮.𝔸.val i (B a k * (c₀ i₀ * X'.ι (aux_sym_10862 F k))) :=
      Filter.eventually_all.2 fun a => (h_step_29913 (Fin r) Finset.univ fun k => B a k * (c₀ i₀ * X'.ι (aux_sym_10862 F k))).mono
        fun i h => h.1
    have aux_sym_1083 : ∀ᶠ i in 𝒮.U, ∀ a k, 𝒮.𝔸.val i (B a k * (c₀ i₀ * X'.ι (aux_sym_10862 F k))) =
        𝒮.𝔸.val i (B a k) * 𝒮.𝔸.val i (c₀ i₀ * X'.ι (aux_sym_10862 F k)) :=
      Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun k => 𝒮.𝔸.val_mul _ _
    filter_upwards [aux_sym_9832, aux_sym_1083, h_step_1815 (Fin r) B, h_step_5155 _ aux_sym_9408] with i hs hm hd hn
    refine ⟨fun a => ?_, by rwa [← hd]⟩
    rw [h_step_46592]
    show 𝒮.𝔸.val i (∑ k, B a k * (c₀ i₀ * X'.ι (aux_sym_10862 F k))) = _
    rw [hs a]
    exact Finset.sum_congr rfl fun k _ => hm a k
  have aux_sym_398 : ∀ᶠ i in 𝒮.U, ∀ w, ∃ p ∈ 𝒯, ∀ k, p.1 k ∈ Φ' ∧ X'.aux_sym_9047 i w (p.1 k) ∧
      aux_sym_5179 w (𝒮.𝔸.val i (c₀ i₀ * X'.ι (p.2 k))) ≤ bound 𝒮 μ i w := by
    filter_upwards [h_step_54498, h_step_53332] with i hi hl w
    obtain ⟨f, c, hfc, hf, h_step_5732⟩ := hi w
    let F : Fin r → Φ := fun k => ⟨f k, (hfc k).1⟩
    have hF : F ∈ good := (h_step_52168 F).2 hf
    have hcd := eq_of_matrix_det_lem_56 _ (hl F hF).2 c (fun k => 𝒮.𝔸.val i (c₀ i₀ * X'.ι (aux_sym_10862 F k)))
      fun a => (h_step_5732 a).symm.trans ((hl F hF).1 a)
    refine ⟨((fun k => j (f k)), aux_sym_10862 F), (h_step_12787 _).2 ⟨F, hF, rfl⟩, fun k => ⟨h_step_23682 _ (hfc k).1, ?_, ?_⟩⟩
    · intro q hq hE
      show aux_sym_5179 w (𝒮.𝔸.val i (X'.ι (j (f k)))) = 1
      rw [hj]
      exact (hfc k).2.1 q hq hE
    · show aux_sym_5179 w (𝒮.𝔸.val i (c₀ i₀ * X'.ι (aux_sym_10862 F k))) ≤ _
      calc _ = aux_sym_5179 w (c k) := by rw [hcd]
        _ ≤ _ := (hfc k).2.2
  have h_step_9445 := aux_sym_5421 𝒮 X' Φ' r aux_sym_5652 cn _ (fun k => j (f₀ k)) g b (fun a => b (e.symm a)) (c₀ i₀) μ 𝒯 h_step_43071
    ⟨fun a => h_step_12634 _ (h_step_55926 a), hb⟩ h_step_51927 hi₀ (by rw [h_step_26873, h_step_27437]) (by rw [h_step_26873]; exact hinv aux_sym_6589) aux_sym_5181 aux_sym_4336 h_step_3470
    aux_sym_6395 h_step_20406 aux_sym_398
  have h_step_47766 := aux_sym_6938 𝒮 X X' j Φ Φ' r _ v (fun a => b (e.symm a)) hΦ h_step_43071 h_step_23682 aux_sym_6589.1 h_step_51927 (by rw [h_step_27437]; exact hW)
  refine ⟨X', Φ', aux_sym_5652, fun a => b (.inl (.inl a)), by simpa using h_step_36076, h_step_43071, ⟨⟨fun a => h_step_12634 _ (h_step_55926 _),
    hb.comp _ (Sum.inl_injective.comp Sum.inl_injective)⟩, fun a a' => h_step_5866 _ (Submodule.subset_span ⟨a, rfl⟩) _
      (Submodule.subset_span ⟨a', rfl⟩)⟩, ?_⟩
  have hn : ((cn : ℝ) + 2) ≤ 2 * r := by exact_mod_cast (by simpa using aux_sym_7077 : cn + 2 ≤ 2 * r)
  have key : 2 * min μ (r * μ) ≤ (cn + 2) * μ := by
    rcases le_total 0 μ with h | h
    · have := min_le_left μ (r * μ)
      nlinarith [Nat.cast_nonneg (α := ℝ) cn]
    · have := min_le_right μ (r * μ)
      nlinarith
  unfold AuxNs1544.aux_sym_5624 at h_step_47766 ⊢
  linarith

end aux_sym_5167.V.aux_sym_6479.aux_sym_66
