import Proofs.Measure.MeasureIntermediateFieldMvpoly8

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.Core.MeasureFinrankNs
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X]

private lemma aux_lem_27348 {Y : Type} [TopologicalSpace Y] {m : ℕ} {W : aux_sym_2191 Y m} {f g : Y → ℂ} (hf : W.aux_sym_8435 f)
    (h : ∀ y ∈ W.Ω, f y = g y) : W.aux_sym_8435 g := fun O σ hσ =>
  (hf O σ hσ).congr fun ξ hξ => (h _ (hσ.2.2 ξ hξ).1).symm

theorem le_of_complex_norm_lem_14 (hl : AuxNs263) (hT : AuxNs272) {n r : ℕ} {X' : Type} [TopologicalSpace X']
    {U V : aux_sym_2191 X (n + 1)} {J : X → ℂ} (hU : U.auxDef_10289) (hUV : U.auxDef_8378 V J) (x : Fin r → X)
    (hxU : ∀ i, x i ∈ U.Ω) (π : X' → X) (d μ : ℕ) (hπ : U.AuxNs151 π d) {L : X → ℝ} (hL : U.AuxNs627 L)
    {φ : X' → ℝ} (hφ : (V.pull π).AuxNs627 φ)
    (hB : ∀ f ∈ (U.pull π).aux_decl_379 (L ∘ π), (∀ i z, π z = x i → (U.pull π).AuxNs4283 f z μ) →
      ∃ C : ℝ, ∀ w ∈ π ⁻¹' V.Ω, ‖f w‖ ^ 2 ≤ C * Real.exp (φ w)) :
    dim ((U.pull π).aux_decl_379 (L ∘ π)) ≤ dim ((V.pull π).aux_decl_379 φ) + r * (d * (μ + n).choose (n + 1)) := by
  classical
  have h_step_1929 := hl.cover (n + 1) X X' U π d hU.1 hπ
  have hU' : (U.pull π).mvpolyEvalDef_9 := h_step_1929.1
  have h_step_22783 : (U.pull π).AuxNs627 (L ∘ π) := h_step_1929.2.2.2.2.2.1 L hL
  have hLc : ContinuousOn (L ∘ π) (π ⁻¹' U.Ω) :=
    ((hl.aux_sym_11016 (n + 1) X' (U.pull π) hU').2.2.2.2.2.2.2.2 _ h_step_22783).1
  obtain ⟨h_step_32125, -, -, h_step_49534⟩ := hl.change (n + 1) X U V J hU hUV
  obtain ⟨h_step_35884, h_step_50921, -, -, hφc⟩ := h_step_49534 X' π d hπ
  obtain ⟨-, aux_sym_9549, -, h_step_44933⟩ := hφc (L ∘ π) hLc
  have hV' : (V.pull π).mvpolyEvalDef_9 := (hl.cover (n + 1) X X' V π d h_step_32125.1 h_step_35884).1
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨_, _, ⟨h, _, h_step_54887, _⟩, _⟩ := hUV
    rw [h_step_54887]; exact fun w hw => hw.1
  set A := Submodule.span ℂ ((U.pull π).aux_decl_379 (L ∘ π)) with h_step_53407
  set B := Submodule.span ℂ ((V.pull π).aux_decl_379 φ) with h_step_18648
  have h_step_39680 : (A : Set (X' → ℂ)) = (U.pull π).aux_decl_379 (L ∘ π) :=
    (hl.mass (n + 1) X' (U.pull π) hU').2.2.1 _
  have h_step_30808 : Module.Finite ℂ A := ((hl.fld_1041 (n + 1) X' (U.pull π) hU').2 _ h_step_22783).2.1
  have h_step_19778 : Module.Finite ℂ B := ((hl.fld_1041 (n + 1) X' (V.pull π) hV').2 _ hφ).2.1
  have h_step_11608 : ∀ f : A, (f : X' → ℂ) ∈ (U.pull π).aux_decl_379 (L ∘ π) := fun f => by
    rw [← h_step_39680]; exact f.2
  let R : (X' → ℂ) →ₗ[ℂ] (X' → ℂ) :=
    { toFun := fun f => (π ⁻¹' V.Ω).indicator f
      map_add' := fun f g => by
        ext w; simp only [Set.indicator_apply, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c f => by
        ext w; simp only [Set.indicator_apply, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  have hR : ∀ f w, R f w = (π ⁻¹' V.Ω).indicator f w := fun _ _ => rfl
  have h_step_45839 : ∀ f, (U.pull π).aux_sym_8435 f → (V.pull π).aux_sym_8435 (R f) := fun f hf =>
    aux_lem_27348 (h_step_50921 f hf) fun y hy => (Set.indicator_of_mem (s := π ⁻¹' V.Ω) hy f).symm
  have h_step_5005 : ∀ f, ∀ w ∉ (V.pull π).Ω, R f w = 0 := fun f w hw => by
    exact Set.indicator_of_notMem (s := π ⁻¹' V.Ω) hw f
  let aux_sym_4497 := R ∘ₗ A.subtype
  have hrange : LinearMap.range aux_sym_4497 = Submodule.span ℂ ((V.pull π).aux_decl_379 (L ∘ π)) := by
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩
      apply Submodule.subset_span
      obtain ⟨hfh, -, C, hC⟩ := h_step_11608 f
      refine ⟨h_step_45839 _ hfh, h_step_5005 _, C, fun w hw => ?_⟩
      simp only [aux_sym_4497, LinearMap.comp_apply, Submodule.subtype_apply, hR]
      rw [Set.indicator_of_mem (s := π ⁻¹' V.Ω) hw]
      exact hC w (hVU hw)
    · rw [Submodule.span_le]
      intro g hg
      obtain ⟨f, hf, hfg⟩ := aux_sym_9549 g hg
      refine ⟨⟨f, by rw [← SetLike.mem_coe, h_step_39680]; exact hf⟩, ?_⟩
      ext w
      simp only [aux_sym_4497, LinearMap.comp_apply, Submodule.subtype_apply, hR, Set.indicator_apply]
      split_ifs with hw
      · exact hfg hw
      · exact (hg.2.1 w hw).symm
  have hinj : Function.Injective aux_sym_4497 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker aux_sym_4497
    rw [hrange] at h1
    have h2 : Module.finrank ℂ (Submodule.span ℂ ((V.pull π).aux_decl_379 (L ∘ π))) = Module.finrank ℂ A := h_step_44933
    rw [h2] at h1
    have h3 : Module.finrank ℂ (LinearMap.ker aux_sym_4497) = 0 := by omega
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.mp h3
  have hfin : ∀ i, (π ⁻¹' {x i}).Finite := fun i => Set.finite_of_encard_eq_coe (hπ.2 (x i) (hxU i))
  have hcard : ∀ i, Nat.card (π ⁻¹' {x i}) = d := fun i => by
    rw [Nat.card_coe_set_eq, Set.ncard_def, hπ.2 (x i) (hxU i)]; rfl
  have : ∀ i, Finite (π ⁻¹' {x i}) := fun i => (hfin i).to_subtype
  let I := Σ i : Fin r, (π ⁻¹' {x i})
  have : Fintype I := Fintype.ofFinite I
  have h_step_9719 : ∀ f ∈ A, (U.pull π).aux_sym_8435 f := fun f hf => by
    rw [← SetLike.mem_coe, h_step_39680] at hf; exact hf.1
  have h_step_31635 : ∀ p : I, ∃ l : A →ₗ[ℂ] (Fin ((μ + (n + 1) - 1).choose (n + 1)) → ℂ),
      ∀ f, l f = 0 → (U.pull π).AuxNs4283 f.1 p.2.1 μ := by
    rintro ⟨i, z, hz⟩
    have h_step_36422 : z ∈ (U.pull π).Ω := by
      show π z ∈ U.Ω
      rw [show π z = x i from hz]; exact hxU i
    exact (hT (n + 1) μ X' (U.pull π) hU' z h_step_36422).2.2 A h_step_9719
  choose l hlv using h_step_31635
  let Φ : A →ₗ[ℂ] (I → Fin ((μ + (n + 1) - 1).choose (n + 1)) → ℂ) := LinearMap.pi l
  let K := LinearMap.ker Φ
  let T := aux_sym_4497 ∘ₗ K.subtype
  have h_step_13983 : Function.Injective T := hinj.comp Subtype.val_injective
  have h_step_39657 : LinearMap.range T ≤ B := by
    rintro _ ⟨f, rfl⟩
    apply Submodule.subset_span
    have aux_sym_706 : ∀ p, l p f.1 = 0 := fun p => by
      have := congrFun (LinearMap.mem_ker.mp f.2) p
      simpa [Φ] using this
    have h_step_17180 : ∀ i z, π z = x i → (U.pull π).AuxNs4283 (f.1 : X' → ℂ) z μ := fun i z hz =>
      hlv ⟨i, z, hz⟩ f.1 (aux_sym_706 _)
    obtain ⟨C, hC⟩ := hB _ (h_step_11608 f.1) h_step_17180
    refine ⟨h_step_45839 _ (h_step_11608 f.1).1, h_step_5005 _, C, fun w hw => ?_⟩
    simp only [T, aux_sym_4497, LinearMap.comp_apply, Submodule.subtype_apply, hR]
    rw [Set.indicator_of_mem (s := π ⁻¹' V.Ω) hw]
    exact hC w hw
  have hK : Module.finrank ℂ K ≤ Module.finrank ℂ B := by
    rw [← LinearMap.finrank_range_of_inj h_step_13983]
    exact Submodule.finrank_mono h_step_39657
  have hΦ : Module.finrank ℂ (LinearMap.range Φ) ≤ r * (d * (μ + n).choose (n + 1)) := by
    refine (Submodule.finrank_le _).trans (le_of_eq ?_)
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Fintype.card_eq_nat_card, Nat.card_sigma]
    simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [show μ + (n + 1) - 1 = μ + n by omega]; ring
  have hrn : Module.finrank ℂ (LinearMap.range Φ) + Module.finrank ℂ K = Module.finrank ℂ A :=
    LinearMap.finrank_range_add_finrank_ker Φ
  show Module.finrank ℂ A ≤ Module.finrank ℂ B + _
  omega

end aux_sym_5167.aux_sym_7962.Core.MeasureFinrankNs
