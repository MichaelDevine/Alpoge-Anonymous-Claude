module
public import Proofs.CoreArithmetic.LocCoreArithmeticEq

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Loc
open Polynomial PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.WittSubspaceWeightNs10.Core

theorem mvpoly_poly_prop_lem_340 {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (x : ι' → S) (e : ι → ι') :
    (mvpolyPolyDef_454 c x).comp (MvPolynomial.rename (R := ℤ) (Sum.map (id : γ → γ) e)).toRingHom = mvpolyPolyDef_454 c (x ∘ e) := by
  refine RingHom.ext fun P => ?_
  show MvPolynomial.eval₂ _ _ (MvPolynomial.rename _ P) = MvPolynomial.eval₂ _ _ P
  rw [MvPolynomial.eval₂_rename, Sum.elim_comp_map]
  rfl

theorem coeff_ne_zero_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Nontrivial S]
    {w : WittVector p S} (hw : IsUnit w) : w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero

theorem coeff_prop_of_witt_prime_lem {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {w : WittVector p S} (hw : IsUnit w) :
    IsUnit (w.coeff 0) :=
  hw.map (WittVector.constantCoeff (p := p) (R := S))

theorem mvpoly_poly_eq_lem_2400 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (v : ι) :
    mvpolyPolyDef_454 c x (MvPolynomial.X (Sum.inr v)) = x v := by
  show MvPolynomial.eval₂ _ _ (MvPolynomial.X _) = _
  rw [MvPolynomial.eval₂_X]
  rfl

theorem witt_subspace_eq_lem_1576 : IsCoreArithmeticEqPred1066 := by
  intro h_step_hyp_21368 h_step_hyp_58114 δ n
  obtain ⟨coreArithmeticDef_2748, h_step_hyp_61688⟩ := h_step_hyp_21368 δ n
  refine ⟨coreArithmeticDef_2748, ?_⟩
  intro γ σ ν η ζ φ _ _ 𝒜 inf_place_fld_8 k M N f D' b c p _ Ω _ _ _ x r Q₀ R hn hW h_norm_le_hyp_160 h_eq_hyp_6184 h_step_hyp_59388 hR1 h_le_hyp_668 sumDef_264 hD' hr
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) Ω).injective p
  set up := (MvPolynomial.rename (R := ℤ) (Sum.map (id : γ → γ) (core_arithmetic_eq_lem_15082 (σ := σ) (ν := ν) (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom
  set x' : σ ⊕ ν → WittVector p Ω := x ∘ core_arithmetic_eq_lem_15082
  have hcomp : (mvpolyPolyDef_454 c x).comp up = mvpolyPolyDef_454 c x' := mvpoly_poly_prop_lem_340 c x core_arithmetic_eq_lem_15082
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (t : WittVector p Ω),
      (P.map up).eval₂ (mvpolyPolyDef_454 c x) t = zmodDef_250 c x' t P := by
    intro P t
    rw [eval₂_map, hcomp]
    rfl
  have h_log_le_hyp_870 : (mvpolyPolyDef_878 𝒜 δ f).W = 𝒜.W.map up := rfl
  have h_step_hyp_31700 : ∀ i, (mvpolyPolyDef_878 𝒜 δ f).witt_subspace_eq_lem_2366 i = (𝒜.witt_subspace_eq_lem_2366 (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have h_step_hyp_3598 : ∀ i, (mvpolyPolyDef_878 𝒜 δ f).mvpolyPolyDef_720 i = (𝒜.mvpolyPolyDef_720 (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have h_step_hyp_34022 : ∀ i, (mvpolyPolyDef_878 𝒜 δ f).submoduleDef_176 i = (𝒜.submoduleDef_176 (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have h_eq_hyp_934 : ∀ j, (mvpolyPolyDef_878 𝒜 δ f).y j = (𝒜.y (f.getD 𝒜.inf) j).map up := fun _ => rfl
  have h_eq_hyp_6296 : (mvpolyPolyDef_878 𝒜 δ f).be = (𝒜.be (f.getD 𝒜.inf)).map up := rfl
  have h_coeff_ne_zero_hyp_14 : mvpolyPolyDef_454 c x (mvpolyPolyDef_878 𝒜 δ f).D = mvpolyPolyDef_454 c x' 𝒜.D := by
    rw [← hcomp]
    rfl
  have h_step_hyp_41848 : mvpolyPolyDef_454 c x (mvpolyPolyDef_878 𝒜 δ f).β = x (artinGaloisDef_450 f (.inr (.inr 1))) := mvpoly_poly_eq_lem_2400 c x _
  have hunit : IsUnit (mvpolyPolyDef_454 c x D') := WittVector.isUnit_of_coeff_zero_ne_zero _ hD'
  obtain ⟨h_step_hyp_36800, h_step_hyp_54472, h_step_hyp_57942, h_step_hyp_47044⟩ := (h_eq_hyp_6184 (WittVector p Ω) (mvpolyPolyDef_454 c x)).1 hunit
  have h_step_hyp_59710 : IsUnit (mvpolyPolyDef_454 c x' 𝒜.D) := h_coeff_ne_zero_hyp_14 ▸ h_step_hyp_36800
  have roots : ∀ P : (WittVector p Ω)[X], P.Monic → P.Separable →
      ∃ Θ : Fin P.natDegree → WittVector p Ω, P = ∏ i, (X - C (Θ i)) ∧ Function.Injective Θ := by
    intro P hP hs
    obtain ⟨Θ, h, hinj⟩ := h_step_hyp_58114 p Ω P hP hs.map
    exact ⟨Θ, h, fun i j hij => hinj (congrArg (fun w : WittVector p Ω => w.coeff 0) hij)⟩
  have h_step_hyp_40052 : ((mvpolyPolyDef_878 𝒜 δ f).W.map (mvpolyPolyDef_454 c x)).Monic := by
    rw [h_log_le_hyp_870]
    exact (𝒜.monic.1.map up).map _
  have h_step_hyp_15612 : ∀ i, (((mvpolyPolyDef_878 𝒜 δ f).witt_subspace_eq_lem_2366 i).map (mvpolyPolyDef_454 c x)).Monic := by
    intro i
    rw [h_step_hyp_31700]
    exact ((𝒜.monic.2 _ i).map up).map _
  obtain ⟨Θ, hΘ, h_step_hyp_30930⟩ := roots _ h_step_hyp_40052 h_step_hyp_57942
  choose ρ hρ h_integrable_hyp_104 using fun i => roots _ (h_step_hyp_15612 i) (h_step_hyp_47044 i)
  have h_nat_deg_eq_hyp_34 : ((mvpolyPolyDef_878 𝒜 δ f).W.map (mvpolyPolyDef_454 c x)).natDegree = 𝒜.W.natDegree := by
    rw [h_log_le_hyp_870, (𝒜.monic.1.map up).natDegree_map, 𝒜.monic.1.natDegree_map]
  have h_step_hyp_14150 : ∀ i, (((mvpolyPolyDef_878 𝒜 δ f).witt_subspace_eq_lem_2366 i).map (mvpolyPolyDef_454 c x)).natDegree = (𝒜.witt_subspace_eq_lem_2366 (f.getD 𝒜.inf) i).natDegree := by
    intro i
    rw [h_step_hyp_31700, ((𝒜.monic.2 _ i).map up).natDegree_map, (𝒜.monic.2 _ i).natDegree_map]
  have : Nonempty (Fin ((mvpolyPolyDef_878 𝒜 δ f).W.map (mvpolyPolyDef_454 c x)).natDegree) := ⟨⟨0, by rw [h_nat_deg_eq_hyp_34]; exact hW⟩⟩
  have h_step_hyp_10440 : ∀ a, zmodDef_250 c x' (Θ a) 𝒜.W = 0 := by
    intro a
    have h0 : ((mvpolyPolyDef_878 𝒜 δ f).W.map (mvpolyPolyDef_454 c x)).eval (Θ a) = 0 := by
      rw [hΘ, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    rw [eval_map, h_log_le_hyp_870, matrix_linear_eq_of_mvpoly_poly_lem_444] at h0
    exact h0
  have hs : ∀ i a, ∃ s, ((mvpolyPolyDef_878 𝒜 δ f).mvpolyPolyDef_720 i).eval₂ (mvpolyPolyDef_454 c x) (Θ a) = ρ i s := by
    intro i a
    have h0 : (((mvpolyPolyDef_878 𝒜 δ f).witt_subspace_eq_lem_2366 i).map (mvpolyPolyDef_454 c x)).eval (((mvpolyPolyDef_878 𝒜 δ f).mvpolyPolyDef_720 i).eval₂ (mvpolyPolyDef_454 c x) (Θ a)) = 0 := by
      rw [eval_map, h_step_hyp_31700, h_step_hyp_3598, matrix_linear_eq_of_mvpoly_poly_lem_444, matrix_linear_eq_of_mvpoly_poly_lem_444]
      exact (h_step_hyp_59388 (WittVector p Ω) x' (Θ a) h_step_hyp_59710 (h_step_hyp_10440 a)).2 _ i
    rw [hρ i, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨s, -, hs⟩ := h0
    exact ⟨s, by simpa [sub_eq_zero] using hs⟩
  choose s hs using hs
  let S : (mvpolyPolyDef_878 𝒜 δ f).ConvexMeasureNs1308 (mvpolyPolyDef_454 c x) (Fin ((mvpolyPolyDef_878 𝒜 δ f).W.map (mvpolyPolyDef_454 c x)).natDegree)
      (fun i => Fin (((mvpolyPolyDef_878 𝒜 δ f).witt_subspace_eq_lem_2366 i).map (mvpolyPolyDef_454 c x)).natDegree) :=
    { Θ := Θ, ρ := ρ, s := s, inj := ⟨h_step_hyp_30930, h_integrable_hyp_104⟩, prod_mem_of_submodule_lem_12 := ⟨hΘ, hρ⟩, mvpolyPolyDef_720 := hs }
  obtain ⟨T, r', h_step_hyp_20162, h_step_hyp_7150, hr', hrange⟩ := ((h_eq_hyp_6184 (WittVector p Ω) (mvpolyPolyDef_454 c x)).2 _ _ S).2 hunit
  obtain ⟨hTs, h_step_hyp_48314, h_step_hyp_55652, h_step_hyp_17190, h_step_hyp_35408⟩ := h_step_hyp_20162
  have h_eq_hyp_2206 : r' = r := funext fun a => (hunit.pow N).mul_left_cancel ((hr' a).trans (hr a).symm)
  have h_step_hyp_44314 : T.forms ⊆ Set.range r := by
    rw [← h_eq_hyp_2206, hrange]
  have h_coeff_ne_zero_hyp_28 : T.vp.coeff 0 ≠ 0 := by
    rw [h_step_hyp_48314]
    exact coeff_ne_zero_of_prime_lem_2 h_step_hyp_54472
  have hcard : ∀ i, Fintype.card (Fin (((mvpolyPolyDef_878 𝒜 δ f).witt_subspace_eq_lem_2366 i).map (mvpolyPolyDef_454 c x)).natDegree) ≤ δ := by
    intro i
    rw [Fintype.card_fin, h_step_hyp_14150]
    exact h_norm_le_hyp_160 i
  have h_eq_hyp_1326 : ∀ a, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => x (.inl l)) Q₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0))
        fun i => T.z i (T.s i a)) R := by
    intro a
    refine sumDef_264 Ω x' (Θ a) (fun j => (T.y j a).coeff 0) (fun i => T.z i (T.s i a)) ((T.be a).coeff 0)
      (coeff_prop_of_witt_prime_lem h_step_hyp_59710) (fun j _ => by rw [h_step_hyp_10440 a]) ?_ ?_ ?_
    · intro j
      have h := (h_step_hyp_35408 a).2.2 j
      rw [h_coeff_ne_zero_hyp_14, h_eq_hyp_934, matrix_linear_eq_of_mvpoly_poly_lem_444] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
    · intro i
      have e : mvpolyPolyDef_454 c x' 𝒜.D * T.z i (T.s i a) =
          zmodDef_250 c x' (zmodDef_250 c x' (Θ a) (𝒜.mvpolyPolyDef_720 (f.getD 𝒜.inf) i)) (𝒜.submoduleDef_176 (f.getD 𝒜.inf) i) := by
        have h := (h_step_hyp_17190 i (T.s i a)).2.2
        rw [h_coeff_ne_zero_hyp_14] at h
        rw [h, hTs]
        show ((mvpolyPolyDef_878 𝒜 δ f).submoduleDef_176 i).eval₂ (mvpolyPolyDef_454 c x) (ρ i (s i a)) = _
        rw [← hs i a, h_step_hyp_34022, h_step_hyp_3598, matrix_linear_eq_of_mvpoly_poly_lem_444, matrix_linear_eq_of_mvpoly_poly_lem_444]
      exact fun j _ => by rw [e]
    · have h := (h_step_hyp_35408 a).2.1
      rw [h_coeff_ne_zero_hyp_14, h_eq_hyp_6296, matrix_linear_eq_of_mvpoly_poly_lem_444] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
  obtain ⟨c₁, hc₁, hc₀⟩ := h_step_hyp_61688 p (MatrixLinearNs370.AlgClosureLoc6 p) Ω inf_place_fld_8 k η ζ _ (Fin M) _ T r
    (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => x (.inl l)) Q₀) R hn hcard h_step_hyp_7150 h_coeff_ne_zero_hyp_28 h_step_hyp_44314 hR1 h_le_hyp_668 h_eq_hyp_1326
  obtain ⟨R', hR', rfl⟩ := Submodule.mem_map.1 hc₁
  refine ⟨R', hR', ?_⟩
  rw [hc₀, h_step_hyp_55652, h_step_hyp_41848]
  rfl

end Arithmetic2.WittSubspaceWeightNs10.Loc
