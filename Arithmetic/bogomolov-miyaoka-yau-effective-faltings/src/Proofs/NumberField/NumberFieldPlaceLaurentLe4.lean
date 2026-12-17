import Proofs.Galois.GaloisNumberFieldPlace3

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs84
open aux_sym_279

private theorem le_of_number_field_place_lem_3 {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
    {A : Subalgebra F F⸨X⸩} {A' : Subalgebra L L⸨X⸩} (j : A →+* A') (v : FinitePlace L) (O' : Subring L)
    (h_step_27837 : ∀ a, a ∈ O' ↔ v a ≤ 1) (φ : A' →ₐ[L] L) (B : Set A) (hB : ∀ f ∈ B, v (φ (j f)) ≤ 1) {f : A'}
    (hf : f ∈ Submodule.span O' (j '' B)) : v (φ f) ≤ 1 := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    exact hB b hb
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (FinitePlace.add_le v _ _).trans (max_le hx hy)
  | smul a x _ hx =>
    rw [Subring.smul_def, map_smul, smul_eq_mul, map_mul]
    simpa using mul_le_mul ((h_step_27837 a).1 a.2) hx (by positivity) zero_le_one

theorem aux_lem_17962 : auxDef_3519 := by
  intro aux_sym_10018 aux_sym_654 extension aux_sym_5632 model aux_sym_5593 splitting aux_sym_6434 aux_sym_6812 aux_sym_8326 g n r ε B hg hε0 aux_sym_3785 hB hM F _ _ hF A I S hA hI h_step_3470 hn h_step_23599
  subst hn
  have := aux_sym_5593 F g A I hA hI
  obtain ⟨L, _, _, _, χ, h_step_43967, aux_sym_8921, hinj, h_step_17180, hσ⟩ := splitting F A I h_step_3470 inferInstance
  have := h_step_43967
  obtain ⟨⟨A', j, hj⟩, aux_sym_9549⟩ := extension F L A
  have hlift := (aux_sym_9549 A' j hj).2 L
  have hχ' : ∀ i, ∃ φ : A' →ₐ[L] L, ∀ f, φ (j f) = χ i f := fun i =>
    hlift (χ i : A →+* L) fun c => by simp
  choose χ' hχ' using hχ'
  have hA' : IsPointedCurve2 g A' := aux_sym_5632 F L g A A' j hj hA
  have h_step_21209 : Function.Injective χ' := fun a b hab =>
    hinj (AlgHom.ext fun f => by rw [← hχ' a f, ← hχ' b f, hab])
  obtain ⟨h_step_25307, hfin, h_step_12597⟩ := aux_sym_10018.2.2.1 F L
  set S' := (hfin (S : Set (FinitePlace F)) S.finite_toSet).toFinset with hS'
  have h_step_43582 : (S' : Set (FinitePlace L)) = aux_sym_325 L (S : Set (FinitePlace F)) := by simp [S']
  have hbelow : ∀ v : FinitePlace L, ∃ w : FinitePlace F, v ∈ aux_sym_325 L {w} := by
    intro v
    have aux_sym_6589 : v ∈ aux_sym_325 L (Set.univ : Set (FinitePlace F)) := h_step_25307 ▸ Set.mem_univ v
    obtain ⟨w, -, hw⟩ := aux_sym_6589
    exact ⟨w, w, rfl, hw⟩
  have h_step_49583 : ∀ (w : FinitePlace F) (v : FinitePlace L), v ∈ aux_sym_325 L {w} → ∀ (ι : A →ₐ[F] F⸨X⸩) (μ : F)
      (O : Subring F) (B₀ : Subalgebra O A), (∀ a, a ∈ O ↔ w a ≤ 1) → Submodule.span F (B₀ : Set A) = ⊤ →
      Module.Finite O (B₀ ⧸ I.comap B₀.val) → Algebra.FormallyUnramified O (B₀ ⧸ I.comap B₀.val) →
        algHomDef_143 χ B₀ v := by
    intro w v aux_sym_6589 ι μ O B₀ hO h_step_26873 hfinite hunr
    refine aux_sym_6434 F L A _ I χ v O B₀ (fun a ha => ?_) h_step_26873 hfinite hunr hinj h_step_17180
    exact ((h_step_12597 w v aux_sym_6589 a).1).2 ((hO a).1 ha)
  have h_step_30032 : ∀ v ∉ S', MarkedReduction2 g χ' v.1 := by
    intro v aux_sym_6589
    obtain ⟨w, hw⟩ := hbelow v
    have h_step_53232 : w ∉ S := fun h_step_53232 => aux_sym_6589 (by
      rw [← Finset.mem_coe, h_step_43582]
      obtain ⟨w', hw', hww'⟩ := hw
      exact ⟨w, h_step_53232, (Set.mem_singleton_iff.1 hw') ▸ hww'⟩)
    obtain ⟨ι, μ, O, B₀, hdisc, hO, hB₀, h_step_26873, hsmooth, hfinite, hunr⟩ := h_step_23599 w h_step_53232
    obtain ⟨ι', O', B', ⟨h_step_18584, h_step_27837, hB', h_step_27437, h_step_20165⟩, h_step_55090⟩ :=
      model F L g A A' j w v ι μ O B₀ hg hj hA hw ⟨hdisc, hO, hB₀, h_step_26873, hsmooth⟩
    have hst := h_step_49583 w v hw ι μ O B₀ hO h_step_26873 hfinite hunr
    refine ⟨ι', algebraMap F L μ, O', B', h_step_18584, h_step_27837, hB', h_step_27437, h_step_20165, fun i => ⟨fun f hf => ?_, ?_⟩⟩
    · have hf' : f ∈ Submodule.span O' (j '' (B₀ : Set A)) := by
        rw [← SetLike.mem_coe, ← h_step_55090]; exact hf
      exact le_of_number_field_place_lem_3 j v O' h_step_27837 (χ' i) B₀
        (fun b hb => by rw [hχ' i b]; exact (hst i).1 b hb) hf'
    · intro k hk
      obtain ⟨b, hb, hb1⟩ := (hst i).2 k hk
      refine ⟨j b, ?_, ?_⟩
      · rw [← SetLike.mem_coe, h_step_55090]
        exact Submodule.subset_span ⟨b, hb, rfl⟩
      · change v (χ' i (j b) - χ' k (j b)) = 1
        rw [hχ' i b, hχ' k b]; exact hb1
  have h_step_7012 : finrank ℚ F * finrank F L = finrank ℚ L := Module.finrank_mul_finrank ℚ F L
  have h_step_25146 : 0 < finrank F L := by
    rcases Nat.eq_zero_or_pos (finrank F L) with h | h
    · have := (finrank_pos : 0 < finrank ℚ L); rw [← h_step_7012, h, mul_zero] at this; omega
    · exact h
  have hLr : finrank ℚ L ≤ r * (finrank F (A ⧸ I)).factorial := by
    rw [← h_step_7012]; exact Nat.mul_le_mul hF aux_sym_8921
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, h_step_42928, hsum⟩ := hM L hLr A' χ' S' hA' h_step_21209 h_step_30032
  have h_step_25068 : ∀ w ∉ (S : Set (FinitePlace F)), Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal := by
    intro w hw
    obtain ⟨ι, μ₀, O, B₀, -, hO, -, h_step_26873, -, hfinite, hunr⟩ := h_step_23599 w hw
    exact aux_sym_6812 F L A _ χ B₀ w hσ fun v aux_sym_6589 => h_step_49583 w v aux_sym_6589 ι μ₀ O B₀ hO h_step_26873 hfinite hunr
  have h_step_43446 := aux_sym_654 F L S S.finite_toSet h_step_25068
  let _ : Algebra F E := ((algebraMap L E).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let h_step_19680 : Fin (finrank F (A ⧸ I)) → A →ₐ[F] E := fun i => (IsScalarTower.toAlgHom F L E).comp (χ i)
  have h_step_3181 : ∀ i f, h_step_19680 i f = algebraMap L E (χ' i (j f)) := fun i f => by
    simp [h_step_19680, hχ' i f]
  refine ⟨E, inferInstance, inferInstance, inferInstance, h_step_19680, μ, ν, ?_, ?_, ?_, ?_, h_step_42928, ?_⟩
  · intro a b hab
    exact hinj (AlgHom.ext fun f => (algebraMap L E).injective (congrArg (fun φ => φ f) hab))
  · intro i f hf
    simp [h_step_19680, h_step_17180 i f hf]
  · intro v
    obtain ⟨ι', hι'⟩ := hμ v
    exact aux_sym_8326 F L E g _ A A' j h_step_19680 χ' v.1 ι' (μ v) hj h_step_3181 hι'
  · intro v
    obtain ⟨ι', hι'⟩ := hν v
    exact aux_sym_8326 F L E g _ A A' j h_step_19680 χ' v.1 ι' (ν v) hj h_step_3181 hι'
  ·
    refine hsum.trans ?_
    rw [← Module.finrank_mul_finrank F L E, Nat.cast_mul, mul_comm (finrank F L : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [h_step_43582]
    set d := finrank F L with hd
    set m := (finrank F (A ⧸ I)).factorial
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast h_step_25146
    have hdm : (d : ℝ) ≤ m := by exact_mod_cast aux_sym_8921
    have aux_sym_5417 : Real.log d ≤ m := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h_step_46413 : 0 ≤ Real.log d := Real.log_nonneg hdR
    have h_step_52295 : (finrank ℚ L : ℝ) ≤ r * d := by
      rw [← h_step_7012]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hF) (Nat.cast_nonneg _)
    have h1 : (finrank ℚ L : ℝ) * Real.log d ≤ r * d * m :=
      (mul_le_mul h_step_52295 aux_sym_5417 h_step_46413 (by positivity)).trans (by rw [mul_assoc])
    have h2 := mul_le_mul_of_nonneg_left h_step_43446 (by linarith : (0 : ℝ) ≤ 1 + ε)
    have h3 : (1 + ε) * ((finrank ℚ L : ℝ) * Real.log d) ≤ 2 * (r * d * m) :=
      mul_le_mul (by linarith) h1 (by positivity) (by norm_num)
    have h4 : B ≤ d * B := le_mul_of_one_le_left hB hdR
    nlinarith [h2, h3, h4]

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs84
