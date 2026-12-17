import Proofs.IntermediateField.IntermediateFieldKaehlerMatrix
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291
open scoped NNReal Classical Matrix

namespace AuxNs4757

section Transport

variable {L Ω V₁ V₂ : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}
  [AddCommGroup V₁] [Module Ω V₁] [AddCommGroup V₂] [Module Ω V₂]

theorem aux_lem_6805 {E : V₁ →ₗ[Ω] V₂} (hE : Function.Injective E) {U : Submodule Ω V₁} {r : ℕ}
    {f : Fin r → V₂} (hf : Submodule.span Ω (Set.range f) = U.map E) :
    ∃ g : Fin r → V₁, Submodule.span Ω (Set.range g) = U ∧ ∀ i, E (g i) = f i := by
  have hmem : ∀ i, ∃ u ∈ U, E u = f i := fun i =>
    (Submodule.mem_map).1 (hf ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose g _ hg using hmem
  refine ⟨g, Submodule.map_injective_of_injective hE ?_, hg⟩
  rw [Submodule.map_span, ← Set.range_comp, show (E ∘ g) = f from funext hg, hf]

theorem of_valuation_linear_map_lem {b : Valuation Ω ℝ≥0} {ν₁ : V₁ → ℝ≥0} {ν₂ : V₂ → ℝ≥0} {E : V₁ →ₗ[Ω] V₂}
    (hν : ∀ v, ν₁ v = ν₂ (E v)) {r : ℕ} {g : Fin r → V₁} {f : Fin r → V₂} (hg : ∀ i, E (g i) = f i)
    (h : AuxNs3290 b ν₂ f) : AuxNs3290 b ν₁ g := by
  intro a
  rw [hν, map_sum]
  simp only [map_smul, hg]
  exact h a

theorem of_submodule_linear_map_lem_4 {ν₁ : aux_sym_3292 L t → V₁ → ℝ≥0} {ν₂ : aux_sym_3292 L t → V₂ → ℝ≥0} {E : V₁ →ₗ[Ω] V₂}
    (hE : Function.Injective E) (hν : ∀ b v, ν₁ b v = ν₂ b (E v)) {U : Submodule Ω V₁}
    (h : AuxNs1126 ν₂ (U.map E)) : AuxNs1126 ν₁ U := by
  refine ⟨fun b => ?_, ?_⟩
  · obtain ⟨r, f, hs, hon⟩ := h.1 b
    obtain ⟨g, hgs, hg⟩ := aux_lem_6805 hE hs
    exact ⟨r, g, hgs, of_valuation_linear_map_lem (hν b) hg hon⟩
  · obtain ⟨N, r, f, hs, aux_sym_8683, a, ha, aux_sym_8854⟩ := h.2
    obtain ⟨g, hgs, hg⟩ := aux_lem_6805 hE hs
    refine ⟨N, r, g, hgs, ?_, a, ha, fun b hb => of_valuation_linear_map_lem (hν b) hg (aux_sym_8854 b hb)⟩
    intro γ b b' hm c
    rw [hν, hν, map_sum, map_sum]
    simp only [map_smul, hg]
    exact aux_sym_8683 γ b b' hm c

theorem eq_of_linear_map_nnreal_lem {ν₁ : V₁ → ℝ≥0} {ν₂ : V₂ → ℝ≥0} {E : V₁ →ₗ[Ω] V₂} (hν : ∀ v, ν₁ v = ν₂ (E v))
    {r : ℕ} (g : Fin r → V₁) : aux_sym_10069 Ω ν₁ g = aux_sym_10069 Ω ν₂ (E ∘ g) := by
  unfold aux_sym_10069
  congr 1
  funext m
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hν, map_sum]
  simp only [map_smul, Function.comp_apply]

theorem eq_of_submodule_linear_map_lem_2 (d₁ : aux_decl_653 L t V₁ V₁ V₁) (d₂ : aux_decl_653 L t V₂ V₂ V₂)
    {ν₁ : aux_sym_3292 L t → V₁ → ℝ≥0} {ν₂ : aux_sym_3292 L t → V₂ → ℝ≥0} {E : V₁ →ₗ[Ω] V₂}
    (hE : Function.Injective E) (hν : ∀ b v, ν₁ b v = ν₂ b (E v)) {U : Submodule Ω V₁}
    [FiniteDimensional Ω U] (h₁ : AuxNs1126 ν₁ U) (h₂ : AuxNs1126 ν₂ (U.map E)) : aux_sym_2348 ν₁ U = aux_sym_2348 ν₂ (U.map E) := by
  obtain ⟨hli, aux_sym_2720⟩ := submodule_lin_indep_eq_lem_5 U
  have h_step_13417 : Submodule.span Ω (Set.range (E ∘ aux_sym_363 U)) = U.map E := by
    rw [Set.range_comp, ← Submodule.map_span, aux_sym_2720]
  have h_step_12263 : LinearIndependent Ω (E ∘ aux_sym_363 U) := hli.map' E (LinearMap.ker_eq_bot.2 hE)
  have a₁ := (d₁.basis ν₁ _ (aux_sym_363 U) (by rw [aux_sym_2720]; exact h₁) hli).2.1
  have a₂ := (d₂.basis ν₂ _ (E ∘ aux_sym_363 U) (by rw [h_step_13417]; exact h₂) h_step_12263).2.1
  rw [aux_sym_2720] at a₁
  rw [h_step_13417] at a₂
  rw [a₁, a₂]
  congr 1
  funext b
  rw [eq_of_linear_map_nnreal_lem (hν b)]

end Transport

section AuxNs985

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {m : ℕ}

variable (Ω) in
def aux_sym_113 (e : Fin m → V) : (Fin m → Ω) →ₗ[Ω] V where
  toFun w := ∑ i, w i • e i
  map_add' w w' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c w := by simp [Finset.smul_sum, smul_smul]

theorem sum_eq_lem_791 (e : Fin m → V) (w : Fin m → Ω) : aux_sym_113 Ω e w = ∑ i, w i • e i := rfl

theorem aux_lem_15891 {e : Fin m → V} (he : LinearIndependent Ω e) : Function.Injective (aux_sym_113 Ω e) := by
  intro w w' h
  have h0 := Fintype.linearIndependent_iff.1 he (w - w') (by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h)
  funext i
  exact sub_eq_zero.1 (h0 i)

theorem aux_eq_lem_10932 (e : Fin m → V) : (⊤ : Submodule Ω (Fin m → Ω)).map (aux_sym_113 Ω e) = .span Ω (Set.range e) := by
  ext x
  simp [Submodule.mem_span_range_iff_exists_fun, sum_eq_lem_791]

theorem aux_lem_6982 (i : Fin m) : (1 : Matrix (Fin m) (Fin m) Ω) i = Pi.single i 1 := by
  funext j
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

theorem matrix_eq_lem_70 (e : Fin m → V) (i : Fin m) : aux_sym_113 Ω e ((1 : Matrix (Fin m) (Fin m) Ω) i) = e i := by
  rw [aux_lem_6982, sum_eq_lem_791, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem matrix_submodule_eq_lem_3 (e : Fin m → V) (S : Set (Fin m)) :
    (Submodule.span Ω ((1 : Matrix (Fin m) (Fin m) Ω) '' S)).map (aux_sym_113 Ω e) = .span Ω (e '' S) := by
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j, hj, (matrix_eq_lem_70 e j).symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, ⟨j, hj, rfl⟩, matrix_eq_lem_70 e j⟩

end AuxNs985


section Line

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem submodule_eq_zero_of_nnreal_lem (aux_sym_6281 : GaloisFinrankAlgHomStruct L t) {V : Type} [AddCommGroup V] [Module Ω V] (ν : aux_sym_3292 L t → V → ℝ≥0) :
    aux_sym_2348 ν (⊥ : Submodule Ω V) = 0 := by
  have aux_sym_6589 : (fun b => aux_sym_6360 (aux_sym_10069 Ω (ν b) (aux_sym_363 (⊥ : Submodule Ω V)))) = (0 : aux_sym_3292 L t → ℝ) := by
    funext b
    have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω V))) := by rw [finrank_bot]; infer_instance
    simp [aux_sym_10069, aux_sym_6360]
  unfold aux_sym_2348
  rw [aux_sym_6589]
  exact aux_sym_6281.fld_1035.aux_sym_256

variable (L t) in
def nnrealDef_41 (b : aux_sym_3292 L t) (w : Fin 1 → Ω) : ℝ≥0 := b.1 (w 0)

theorem aux_lem_29343 (b : aux_sym_3292 L t) : AuxNs3290 b.1 (nnrealDef_41 L t b) (fun _ : Fin 1 => (1 : Fin 1 → Ω)) := by
  intro a
  simp [nnrealDef_41, Finset.univ_unique]

theorem submodule_eq_lem_54 : Submodule.span Ω (Set.range fun _ : Fin 1 => (1 : Fin 1 → Ω)) = ⊤ := by
  rw [eq_top_iff]
  rintro w -
  have hw : w = w 0 • (1 : Fin 1 → Ω) := by
    funext i
    fin_cases i
    simp
  rw [hw]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

theorem submodule_lem_4 : AuxNs1126 (nnrealDef_41 L t) (⊤ : Submodule Ω (Fin 1 → Ω)) := by
  refine ⟨fun b => ⟨1, _, submodule_eq_lem_54, aux_lem_29343 b⟩, AuxNs345.aux_decl_417, 1, _, submodule_eq_lem_54, ?_, 1, one_ne_zero,
    fun b _ => aux_lem_29343 b⟩
  intro γ b b' hm a
  simp only [nnrealDef_41, Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact hm _

theorem submodule_eq_zero_lem_2 (k : AuxStruct41) (hB : AuxNs311 L t) : aux_sym_2348 (nnrealDef_41 L t) (⊤ : Submodule Ω (Fin 1 → Ω)) = 0 := by
  have d := k.fld_761.degree L Ω t hB (Fin 1 → Ω) (Fin 1 → Ω) (Fin 1 → Ω)
  have h := (d.line (nnrealDef_41 L t) ⊤ 1 submodule_lem_4 Submodule.mem_top one_ne_zero).2
  have hs : (Ω ∙ (1 : Fin 1 → Ω)) = ⊤ := by
    rw [← submodule_eq_lem_54, Set.range_const]
  rw [hs] at h
  rw [h]
  unfold aux_sym_6081
  simp only [nnrealDef_41, Pi.one_apply, map_one, aux_sym_1385]
  exact (k.fld_761.mean L Ω t hB).fld_1035.aux_sym_256

theorem matrix_eq_zero_lem_17 (k : AuxStruct41) (hB : AuxNs311 L t) (i : Fin 1) :
    aux_sym_302 (Ω := Ω) (nnrealDef_41 L t) (1 : Matrix (Fin 1) (Fin 1) Ω) i = 0 := by
  have h1 : Submodule.span Ω ((1 : Matrix (Fin 1) (Fin 1) Ω) '' {j | j ≤ i}) = ⊤ := by
    rw [eq_top_iff, ← submodule_eq_lem_54]
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    refine ⟨0, show (0 : Fin 1) ≤ i from (Subsingleton.elim _ _).le, ?_⟩
    funext x
    rw [Subsingleton.elim x 0]
    exact Matrix.one_apply_eq (0 : Fin 1)
  have h2 : Submodule.span Ω ((1 : Matrix (Fin 1) (Fin 1) Ω) '' {j | j < i}) = ⊥ := by
    refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨j, hj, -⟩
    exact absurd (show j < i from hj) (by simp [Subsingleton.elim j i])
  unfold aux_sym_302
  rw [h1, h2, submodule_eq_zero_lem_2 k hB, submodule_eq_zero_of_nnreal_lem (k.fld_761.mean L Ω t hB)]
  ring

end Line

end AuxNs4757

open AuxNs4757 in
theorem aux_sym_2969 : auxDef_5536 := by
  intro k hSub h_step_47216 h_step_27187 L Ω _ _ _ t hB r ν hν s Ξ κ ε hκ aux_sym_5417 hε
  have aux_sym_6281 : GaloisFinrankAlgHomStruct L t := k.fld_761.mean L Ω t hB
  have aux_sym_2682 := k.fld_761.degree L Ω t hB (Fin r → Ω) (Fin s → Ω) (Fin s → Ω)
  have aux_sym_8429 := k.fld_761.degree L Ω t hB (Fin s → Ω) (Fin s → Ω) (Fin s → Ω)
  have hμ := (aux_sym_2682.aux_sym_8109 ν Ξ.mulVecLin ⊤ hν).1
  have hk := hSub L Ω t hB r ν hν s Ξ
  have aux_sym_6142 : 0 ≤ aux_sym_181 (aux_sym_7170 ν Ξ) := by
    have h := hk ⊥ bot_le
    rwa [submodule_eq_zero_of_nnreal_lem aux_sym_6281] at h
  have hle : ∀ b v, aux_decl_310 (ν b) Ξ.mulVecLin ⊤ (Ξ *ᵥ v) ≤ ν b v := fun b v =>
    csInf_le (OrderBot.bddBelow _) ⟨v, Submodule.mem_top, Matrix.mulVecLin_apply Ξ v, rfl⟩
  have hfac : ∀ a a', Ξ *ᵥ a = Ξ *ᵥ a' → κ ⬝ᵥ a = κ ⬝ᵥ a' := fun a a' h =>
    sub_eq_zero.1 (by rw [← dotProduct_sub]; exact hκ _ (by rw [Matrix.mulVec_sub, h, sub_self]))
  obtain ⟨n', e, hli, aux_sym_2720, hsum⟩ := h_step_47216 L Ω t hB (Fin s → Ω) (fun b => aux_decl_310 (ν b) Ξ.mulVecLin ⊤)
    ((⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin) (aux_sym_181 (aux_sym_7170 ν Ξ)) (ε / 2) hμ hk (half_pos hε)
  rcases n' with _ | n
  ·
    have hz : ∀ v, Ξ *ᵥ v = 0 := fun v => by
      have h : Ξ *ᵥ v ∈ (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin := ⟨v, trivial, rfl⟩
      rw [← aux_sym_2720, Set.range_eq_empty, Submodule.span_empty] at h
      exact (Submodule.mem_bot Ω).1 h
    have h_step_18868 : κ = 0 := funext fun i => by
      have h := hκ (Pi.single i 1) (hz _)
      rwa [dotProduct_single, mul_one] at h
    refine ⟨0, 0, 0, nnrealDef_41 L t, submodule_lem_4, fun b v => ?_, by rw [h_step_18868, Matrix.vecMul_zero],
      ⟨{0}, fun b => ⟨0, by simp, fun v _ => by simp⟩⟩, fun i => (matrix_eq_zero_lem_17 k hB i).ge, ?_⟩
    · rw [Matrix.zero_mulVec]
      simp [nnrealDef_41]
    · rw [submodule_eq_zero_lem_2 k hB]
      linarith
  ·
    have h_step_53596 := aux_lem_15891 hli
    have hrange : (⊤ : Submodule Ω (Fin (n + 1) → Ω)).map (aux_sym_113 Ω e) =
        (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin := by
      rw [aux_eq_lem_10932, aux_sym_2720]
    obtain ⟨h_step_47281, h_step_9237⟩ : ∃ h_step_47281 : aux_sym_3292 L t → (Fin (n + 1) → Ω) → ℝ≥0,
        ∀ b w, h_step_47281 b w = aux_decl_310 (ν b) Ξ.mulVecLin ⊤ (aux_sym_113 Ω e w) := ⟨_, fun _ _ => rfl⟩
    have hA : AuxNs1126 h_step_47281 ⊤ := of_submodule_linear_map_lem_4 h_step_53596 h_step_9237 (by rw [hrange]; exact hμ)
    obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective (aux_sym_113 Ω e) (LinearMap.ker_eq_bot.2 h_step_53596)
    obtain ⟨π, hπ⟩ : ∃ π : Matrix (Fin (n + 1)) (Fin r) Ω, ∀ v, aux_sym_113 Ω e (π *ᵥ v) = Ξ *ᵥ v := by
      refine ⟨LinearMap.toMatrix' (P ∘ₗ Ξ.mulVecLin), fun v => ?_⟩
      have h : Ξ *ᵥ v ∈ (⊤ : Submodule Ω (Fin (n + 1) → Ω)).map (aux_sym_113 Ω e) := by
        rw [hrange]
        exact ⟨v, trivial, rfl⟩
      obtain ⟨w, -, hw⟩ := h
      rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, Matrix.mulVecLin_apply, ← hw,
        ← LinearMap.comp_apply P (aux_sym_113 Ω e), hP, LinearMap.id_apply]
    have hpre : ∀ j, ∃ u, Ξ *ᵥ u = e j := fun j => by
      have h : e j ∈ (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin := aux_sym_2720 ▸ Submodule.subset_span ⟨j, rfl⟩
      obtain ⟨u, -, hu⟩ := h
      exact ⟨u, hu⟩
    choose u hu using hpre
    obtain ⟨h_step_54886, h_step_38624⟩ : ∃ h_step_54886 : Fin (n + 1) → Ω, ∀ j, h_step_54886 j = κ ⬝ᵥ u j := ⟨_, fun _ => rfl⟩
    have h_step_22470 : ∀ w, Ξ *ᵥ (∑ j, w j • u j) = aux_sym_113 Ω e w := fun w => by
      rw [← Matrix.mulVecLin_apply, map_sum, sum_eq_lem_791]
      simp only [map_smul, Matrix.mulVecLin_apply, hu]
    have h_step_16954 : ∀ w, κ ⬝ᵥ (∑ j, w j • u j) = h_step_54886 ⬝ᵥ w := fun w => by
      simp only [dotProduct, h_step_38624, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have h_step_2030 : ∀ w a, aux_sym_113 Ω e w = Ξ *ᵥ a → h_step_54886 ⬝ᵥ w = κ ⬝ᵥ a := fun w a h => by
      rw [← h_step_16954]
      exact hfac _ _ (by rw [h_step_22470, h])
    have h_step_15026 : algHomFinsetDef_4 h_step_47281 h_step_54886 := by
      obtain ⟨Z, aux_sym_5944⟩ := aux_sym_5417
      refine ⟨Z, fun b => ?_⟩
      obtain ⟨c, hc, h_step_8070⟩ := aux_sym_5944 b
      refine ⟨c, hc, fun w hw => ?_⟩
      have hmem : aux_sym_113 Ω e w ∈ (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin := by
        rw [← hrange]
        exact ⟨w, trivial, rfl⟩
      obtain ⟨a, -, ha, hna⟩ :=
        ((k.fld_761.norm Ω (Fin r → Ω) (Fin s → Ω) b.1).linear_map_nnreal_fld_2 (ν b) Ξ.mulVecLin ⊤ (hν.1 b)).2 _ hmem
      rw [h_step_2030 w a (by rw [← ha, Matrix.mulVecLin_apply])]
      exact h_step_8070 a (by rw [hna, ← h_step_9237]; exact hw)
    have aux_sym_2809 := k.fld_761.degree L Ω t hB (Fin (n + 1) → Ω) (Fin (n + 1) → Ω) (Fin (n + 1) → Ω)
    have aux_sym_5024 : ∀ i, aux_sym_302 (Ω := Ω) h_step_47281 (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Ω) i =
        aux_sym_302 (Ω := Ω) (fun b => aux_decl_310 (ν b) Ξ.mulVecLin ⊤) e i := fun i => by
      have hS : ∀ S : Set (Fin (n + 1)),
          aux_sym_2348 h_step_47281 (Submodule.span Ω ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Ω) '' S)) =
            aux_sym_2348 (fun b => aux_decl_310 (ν b) Ξ.mulVecLin ⊤) (Submodule.span Ω (e '' S)) := fun S => by
        rw [← matrix_submodule_eq_lem_3 (Ω := Ω) e S]
        exact eq_of_submodule_linear_map_lem_2 aux_sym_2809 aux_sym_8429 h_step_53596 h_step_9237 (aux_sym_2809.sub _ _ _ hA le_top)
          (aux_sym_8429.sub _ _ _ hμ (by rw [← hrange]; exact Submodule.map_mono le_top))
      unfold aux_sym_302
      rw [hS, hS]
    obtain ⟨ν', hν', hle', h_step_22923, hst', h_step_22395⟩ := h_step_27187 L Ω t hB (n + 1) h_step_47281 hA h_step_54886 (ε / 2) h_step_15026 (half_pos hε)
    refine ⟨n, π, h_step_54886, ν', hν', fun b v => ?_, ?_, h_step_22923, hst', ?_⟩
    · calc ν' b (π *ᵥ v) ≤ h_step_47281 b (π *ᵥ v) := hle' b _
        _ = aux_decl_310 (ν b) Ξ.mulVecLin ⊤ (Ξ *ᵥ v) := by rw [h_step_9237, hπ]
        _ ≤ ν b v := hle b v
    · funext i
      have h := h_step_2030 (π *ᵥ Pi.single i 1) (Pi.single i 1) (hπ _)
      rwa [Matrix.dotProduct_mulVec, dotProduct_single, dotProduct_single, mul_one, mul_one] at h
    · simp only [aux_sym_5024] at h_step_22395
      linarith

end aux_sym_5167.AuxNs6225.AuxNs18
