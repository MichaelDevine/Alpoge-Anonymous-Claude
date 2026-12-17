import Proofs.Derivation.DerivationSubalgebraComplex
import Proofs.Galois.GaloisMvpolyRingHom2

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone
open aux_sym_279

section Weights
variable {X : Type} [TopologicalSpace X] {n : ℕ}

private theorem aux_lem_28322 {U : aux_sym_2191 X n} {B : X → ℝ} (h : U.AuxNs670 B) : U.AuxNs627 B :=
  Submodule.subset_span h

private theorem aux_lem_18943 {U : aux_sym_2191 X n} {φ : X → ℝ} (c : ℝ) (hα : U.AuxNs670 U.α)
    (h : U.AuxNs670 (φ + c • U.α)) : U.AuxNs627 φ := by
  have hφ : φ = (φ + c • U.α) - c • U.α := by simp
  rw [hφ]
  exact Submodule.sub_mem _ (aux_lem_28322 h) (Submodule.smul_mem _ c (aux_lem_28322 hα))

private theorem aux_lem_23646 (hP : complexContinuousDef_4) (U : aux_sym_2191 X n) {T : AuxNs444 X n} {φ φ' : X → ℝ}
    (e : ℤ) (h : T.aux_sym_72 φ) (h' : T.aux_sym_72 φ') : T.aux_sym_72 (φ + (e : ℝ) • φ') :=
  ((hP n X U φ φ').2.1 T e).2 h h'

private theorem aux_lem_524 (hP : complexContinuousDef_4) (U : aux_sym_2191 X n) (T : AuxNs444 X n) : T.aux_sym_72 0 :=
  ((hP n X U 0 0).2.1 T 0).1

end Weights

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ}

private theorem of_subalgebra_lem_2 (A : AuxNs5089 k K n) (P : AuxNs28 K) (a : Fin A.N → Fin n → ℕ) {R : Subalgebra k K}
    (U : aux_sym_2191 (aux_sym_7939 R) n) (c M j e r : ℕ) : target A P a U c M j e r =
      0 + ((M : ℤ) : ℝ) • aux_decl_386 A U c (auxDef_8304 A a) + ((-(j : ℤ) : ℤ) : ℝ) • P.aux_decl_202 0 + ((j : ℤ) : ℝ) • P.aux_decl_202 1 +
        ((-(e : ℤ) : ℤ) : ℝ) • P.aux_decl_202 4 + ((r : ℤ) : ℝ) • P.aux_sym_7269 := by
  funext x
  simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  push_cast
  ring

private theorem eq_of_subalgebra_lem_7 (A : AuxNs5089 k K n) (P : AuxNs28 K) (a : Fin A.N → Fin n → ℕ) {R : Subalgebra k K}
    (U : aux_sym_2191 (aux_sym_7939 R) n) (c M j e r : ℕ) :
    aux_decl_386 A U c (auxDef_8304 A a) + target A P a U c M j e r = target A P a U c (M + 1) j e r := by
  funext x
  simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem aux_lem_2691 : auxDef_3213 := by
  intro h principal exact finite base aux_sym_2006 k K _ _ _ _ n c P A a l R U h_step_34073 h_step_3722 hvol hlead h_step_17833 hunit h_step_38824
    hm B hn h_step_47203 aux_sym_6395 h_step_17637
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨h_step_31574, h_step_34892, N, b, T, aux_sym_6518, ψ, σ, a₀, h_step_36678, h_step_41585, hle, hle', hθ, h_step_39309, h_step_45624, hT⟩ :=
    aux_sym_2006 k K (n + 1) c P A a l R U h_step_34073 h_step_3722 hvol hlead h_step_17833 hunit h_step_38824 hm
  set κ := aux_decl_386 A U c (auxDef_8304 A a)
  have h_step_18435 : U.auxDef_10289 := h_step_38824.aux_sym_645
  have h_step_37212 : U.mvpolyEvalDef_9 := h_step_18435.1
  obtain ⟨-, -, -, -, -, -, hα, -, h_step_6903⟩ := h.aux_sym_8186.aux_sym_11016 (n + 1) (aux_sym_7939 R) U h_step_37212
  have hcovers : AuxNs295 U T := h_step_41585.covers
  have h_step_23681 : U.AuxNs627 κ := aux_lem_18943 _ hα h_step_45624
  have h_step_41447 : U.AuxNs627 ((P.m : ℝ) • ψ) := aux_lem_18943 _ hα h_step_39309
  have h_step_23964 : U.AuxNs627 ψ := by
    have hψ : ψ = (P.m : ℝ)⁻¹ • ((P.m : ℝ) • ψ) := by
      rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hm.ne'), one_smul]
    rw [hψ]
    exact Submodule.smul_mem _ _ h_step_41447
  have h_step_14458 : U.AuxNs627 P.θ :=
    Submodule.sub_mem _ (aux_lem_28322 (h_step_31574 2)) (aux_lem_28322 (h_step_31574 3))
  have h_step_10795 : ∀ v, U.AuxNs627 (U.aux_sym_4646 ((P.m : ℝ) • ψ) κ v) := fun v =>
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (aux_lem_28322 hα))
      (Submodule.smul_mem _ _ h_step_41447)) (Submodule.smul_mem _ _ h_step_23681)
  have h_step_22947 : ∀ M j e r, U.AuxNs627 (target A P a U c M j e r) := fun M j e r =>
    Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ h_step_23681)
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ (aux_lem_28322 (h_step_31574 0)) (aux_lem_28322 (h_step_31574 1)))))
      (Submodule.smul_mem _ _ (aux_lem_28322 (h_step_31574 4)))) (Submodule.smul_mem _ _ (aux_lem_28322 h_step_34892))
  have h_step_683 : ∀ v γ, (T γ).aux_sym_72 (U.aux_sym_4646 ((P.m : ℝ) • ψ) κ v) := by
    intro v γ
    have h_step_14397 : U.aux_sym_4646 ((P.m : ℝ) • ψ) κ v =
        0 + ((v.1 : ℤ) : ℝ) • U.α + ((v.2.1 : ℤ) : ℝ) • ((P.m : ℝ) • ψ) + ((v.2.2 : ℤ) : ℝ) • κ := by
      simp [aux_sym_2191.aux_sym_4646]
    rw [h_step_14397]
    exact aux_lem_23646 principal U _ (aux_lem_23646 principal U _
      (aux_lem_23646 principal U _ (aux_lem_524 principal U _) (hT γ).2.2.1) (hT γ).2.2.2.1)
      (hT γ).2.2.2.2.1
  have h_step_39368 : ∀ M j e r γ, (T γ).aux_sym_72 (target A P a U c M j e r) := by
    intro M j e r γ
    have hγ := hT γ
    rw [of_subalgebra_lem_2]
    refine aux_lem_23646 principal U _ (aux_lem_23646 principal U _ (aux_lem_23646 principal U _
      (aux_lem_23646 principal U _ (aux_lem_23646 principal U _ (aux_lem_524 principal U _)
      hγ.2.2.2.2.1) (hγ.2.2.2.2.2.2 0)) (hγ.2.2.2.2.2.2 1)) (hγ.2.2.2.2.2.2 4)) hγ.2.2.2.2.2.1
  have h_step_12109 : ∀ Λ, ContinuousOn Λ U.Ω → (∀ γ, (T γ).aux_sym_72 Λ) → B.auxDef_10442 U κ Λ := fun Λ hΛ h_step_34305 =>
    h.aux_sym_889 (n + 1) N (aux_sym_7939 R) U B T P.θ κ Λ (fun γ => a (b γ)) h_step_18435 hcovers (h_step_6903 κ h_step_23681).1 hΛ
      (fun γ => ⟨(hT γ).1, h_step_34305 γ, (hT γ).2.1⟩) aux_sym_6395
  have h_step_15124 : B.aux_decl_860 U ψ κ P.θ P.m :=
    { aux_sym_645 := h_step_18435
      pos := hm
      bound := h.bound (n + 1) (aux_sym_7939 R) U B ψ h_step_37212 h_step_23964
        (((principal (n + 1) (aux_sym_7939 R) U P.ψ ψ).2.2.2 hle').2.2 hle B h_step_47203)
      fld_2996 := h.fld_2996 (n + 1) (aux_sym_7939 R) U B P.θ h_step_37212 h_step_14458 aux_sym_6395 h_step_17637
      aux_sym_9253 := h.aux_sym_9253 (n + 1) N (aux_sym_7939 R) U B T P.θ (fun γ => a (b γ)) h_step_18435 hcovers (fun γ => (hT γ).1) aux_sym_6395
      free := ⟨c, h_step_45624, h_step_39309⟩
      boundary := ⟨⟨P.aux_decl_202 2, P.aux_decl_202 3, h_step_31574 2, h_step_31574 3, rfl⟩, hθ⟩
      finite := finite (n + 1) N (aux_sym_7939 R) U T P.θ κ (fun γ => a (b γ)) h_step_18435 hcovers (h_step_6903 _ h_step_14458).1
        (h_step_6903 κ h_step_23681).1 (fun γ => ⟨(hT γ).1, (hT γ).2.1⟩)
      aux_sym_889 := fun v => h_step_12109 _ (h_step_6903 _ (h_step_10795 v)).1 (h_step_683 v)
      exact := ⟨_, fun v => exact (n + 1) _ N c (aux_sym_7939 R) U _ aux_sym_6518 T σ a₀ h_step_18435 h_step_36678 h_step_41585 _ (h_step_10795 v)
        (h_step_683 v)⟩ }
  refine ⟨fun ε hε => ?_, fun M j e r => ⟨(h_step_6903 _ (h_step_22947 M j e r)).1, ?_⟩⟩
  · have hpos := h.positive n P.m (aux_sym_7939 R) B U ψ κ P.θ h_step_15124 ε hε
    obtain ⟨C, hC⟩ := hle'
    have h_step_35510 : U.Le (κ - ψ + ε • U.α) (κ - P.ψ + ε • U.α) :=
      ⟨C, fun x hx => by simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; linarith [hC x hx]⟩
    exact ((principal (n + 1) (aux_sym_7939 R) U _ _).2.2.2 h_step_35510).2.1 hpos
  · rw [← eq_of_subalgebra_lem_7]
    exact base (n + 1) (aux_sym_7939 R) U B κ _ h_step_37212
      (h_step_12109 _ (h_step_6903 _ (h_step_22947 M j e r)).1 (h_step_39368 M j e r))

end aux_sym_5167.aux_sym_7962.Cone
