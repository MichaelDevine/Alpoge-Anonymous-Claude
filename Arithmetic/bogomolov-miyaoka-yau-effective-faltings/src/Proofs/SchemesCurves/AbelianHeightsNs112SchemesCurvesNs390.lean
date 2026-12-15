import Proofs.MatrixLinear.AbelianHeightsNs112MatrixLinearLe
import Proofs.SchemesCurves.SchemeMvpolyPolyStruct6
import Proofs.SchemesCurves.SchemeConvexMeasureLe

noncomputable section

namespace Arithmetic2.Parshin.AbelianHeightsNs112

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry IsLocalRing
open Scheme
open scoped Classical TensorProduct

section

variable {O A Ω : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing A] [Algebra O A] [Field Ω]
  {ν : ℕ} (J : Ideal A) (ev : Fin ν → A →+* Ω) (m : Fin ν → ℕ) (ρ : O →+* Ω)

structure SchemesCurvesNs390 : Prop where
  const : ∀ p a, ev p (algebraMap O A a) = ρ a
  closed : ∀ _ : Fin ν, IsLocalHom ρ
  zero : ∀ p, ∀ f ∈ J, ev p f = 0
  IsConvexMeasureLePred100 : ∀ p, m p = 1 ∨ ∀ (a : O) f, ev p f ≠ 0 → a • f ∈ J → a ∈ maximalIdeal O ^ m p

variable {J ev m ρ}

theorem SchemesCurvesNs390.core_arithmetic_prop_lem_8 (h : SchemesCurvesNs390 J ev m ρ) {N : ℕ} (g : Fin N → A) (x : Fin N → O) (p : Fin ν) :
    ev p (∑ k, x k • g k) = ∑ k, ρ (x k) * ev p (g k) := by
  simp only [map_sum, Algebra.smul_def, map_mul, h.const]

theorem SchemesCurvesNs390.matrix_linear_eq_lem_192 (h : SchemesCurvesNs390 J ev m ρ) {N N' N'' : ℕ} {g : Fin N → A} {g' : Fin N' → A}
    {g'' : Fin N'' → A} (h1 : LinearIndependent Ω fun j k => ev j (g k))
    (h2 : LinearIndependent Ω fun j k => ev j (g' k)) (h3 : ∀ i l, ∃ x : Fin N'' → O, g i * g' l = ∑ k, x k • g'' k) :
    LinearIndependent Ω fun j k => ev j (g'' k) := by
  refine Fintype.linearIndependent_iff.2 fun c hc j => by_contra fun hj => h1.ne_zero j (funext fun i => ?_)
  refine (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 h2 (fun j => c j * ev j (g i)) (funext fun l => ?_)
    j)).resolve_left hj
  obtain ⟨x, hx⟩ := h3 i l
  have := fun k => congrFun hc k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
  simp only [mul_assoc, ← map_mul, hx, h.core_arithmetic_prop_lem_8, Finset.mul_sum, mul_left_comm (c _)]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, this, mul_zero, Finset.sum_const_zero]

theorem SchemesCurvesNs390.complex_analytic_mem_lem (h : SchemesCurvesNs390 J ev m ρ) {N : ℕ} {g : Fin N → A} (h1 : LinearIndependent Ω fun j k => ev j (g k)) :
    ∃ γ : Matrix (Fin N) (Fin N) O, IsUnit γ.det ∧ ∀ (y : Fin N → O) (j : Fin N) (hj : j < ν),
      ∑ i, y i • ∑ k, γ i k • g k ∈ J → y j ∈ maximalIdeal O ^ m ⟨j, hj⟩ := by
  rcases Nat.eq_zero_or_pos ν with h0 | h0
  · exact ⟨1, by simp, fun _ _ hj => by omega⟩
  have := h.closed ⟨0, h0⟩
  let _ := (ResidueField.lift ρ).toAlgebra
  have hρ : ∀ a, ρ a = algebraMap _ Ω (residue O a) := fun a => (ResidueField.lift_residue_apply ρ a).symm
  obtain ⟨l, hl⟩ := mvpoly_poly_ideal_eq_lem_2 (κ := ResidueField O) _ h1
  choose z hz using fun j k => residue_surjective (l j (ev j (g k)))
  have linear_recurrence_eq_lem_486 : ∀ j (x : Fin N → O), ev j (∑ k, x k • g k) = 0 →
      Fintype.linearCombination O (z j) x ∈ maximalIdeal O := fun j x hx => by
    have := congrArg (l j) (h.core_arithmetic_prop_lem_8 g x _ ▸ hx)
    rw [← residue_eq_zero_iff]
    simpa [hρ, ← Algebra.smul_def, Fintype.linearCombination_apply, hz] using this
  choose r r1 r2 using fun j => ideal_mem_of_submodule_lem_4 ((J.restrictScalars O).comap (Fintype.linearCombination O g))
    (Fintype.linearCombination O (z j)) (m j) fun a ha x hx => linear_recurrence_eq_lem_486 j x (by_contra fun h0 => ha (by
      rw [Submodule.mem_comap, map_smul] at hx
      rcases h.IsConvexMeasureLePred100 j with e | e
      · have := h.zero j _ hx
        rw [Algebra.smul_def, map_mul, h.const, hρ] at this
        rw [e, pow_one, ← residue_eq_zero_iff]
        exact (map_eq_zero _).1 ((mul_eq_zero.1 this).resolve_right h0)
      · exact e a _ h0 hx))
  obtain ⟨τ, h_le_hyp_8912, h_le_hyp_5996⟩ := matrix_det_lt_of_lin_indep_lem (fun j k => r j (Pi.single k 1)) (by
    convert hl using 3 with j k
    have := (residue_eq_zero_iff _).2 (r1 j (Pi.single k 1))
    rwa [map_sub, sub_eq_zero, Fintype.linearCombination_apply_single, one_smul, hz] at this)
  rw [← Matrix.det_transpose] at h_le_hyp_8912
  refine ⟨τ.transpose⁻¹, Matrix.isUnit_nonsing_inv_det _ h_le_hyp_8912, fun y j hj => ?_⟩
  have e1 : ∑ i, y i • ∑ k, τ.transpose⁻¹ i k • g k = ∑ k, Matrix.vecMul y τ.transpose⁻¹ k • g k := by
    simp only [Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
    exact Finset.sum_comm
  have e2 : y j = r ⟨j, hj⟩ (Matrix.vecMul y τ.transpose⁻¹) := by
    conv_lhs => rw [← Matrix.vecMul_one y, ← Matrix.nonsing_inv_mul _ h_le_hyp_8912, ← Matrix.vecMul_vecMul]
    rw [LinearMap.pi_apply_eq_sum_univ, Matrix.vecMul_transpose]
    simp only [Matrix.mulVec, dotProduct, h_le_hyp_5996 j hj, smul_eq_mul, mul_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    exact funext fun i => by simp [Pi.single_apply, eq_comm]
  rw [e1, e2]
  exact fun matrix_eq_zero_lem_168 => r2 _ _ matrix_eq_zero_lem_168

end

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (d : Derivation F K K) {n : ℕ}
  (B : Fin n → Subalgebra O K) (θ : Fin n → K)

def AbelianHeightsNs8 : Prop := (∀ i, ConvexMeasureStruct14 O d (B i) (θ i)) ∧
  ∀ W : ValuationSubring K, Scheme.WittSubspaceWeightNs2 O W → ∃ i, (B i : Set K) ⊆ W

def LinIndepSumStruct10 [IsDiscreteValuationRing O] (μ : ℕ) : Prop := ∃ (k : Type) (_ : Field k) (ν N : ℕ)
  (ev : Fin ν → (∀ i, B i) →+* k) (m : Fin ν → ℕ) (ρ : O →+* k) (φ : Fin N → K) (g : Fin N → ∀ i, B i),
    SchemesCurvesNs390 (matrix_linear_eq_lem_128 O d B θ) ev m ρ ∧ (∀ j, MatrixLinearNs2330 d 2 (φ j)) ∧ (∀ j i, (g j i : K) = φ j / θ i ^ 2) ∧
      (LinearIndependent k fun p j => ev p (g j)) ∧ μ ≤ ∑ p, m p

end

theorem submodule_eq_lem_8 (h_step_hyp_53560 : ArtinGaloisCoreNs) (h_eq_hyp_1110 : CardNatDegStruct) : ArtinGaloisStruct466 fun {F K} _ _ _ _ O d => ∀ (n : ℕ) (B : Fin n → _) θ,
    AbelianHeightsNs8 O d B θ → ∀ (w N : ℕ) (e : Fin N → K), LinearIndependent F e →
      (∀ φ, MatrixLinearNs2330 d w φ ↔ φ ∈ Submodule.span F (.range e)) → ∃ G : Fin N → K, LinearRecurrenceNs4 O d B θ w G := by
  intro F K _ _ _ _ h_mem_hyp_2840 O d hO hd n B θ hA w N e he h_step_hyp_4060
  have : IsDiscreteValuationRing O := (h_step_hyp_53560 F O hO).1
  let T : (Fin N → F) →ₗ[F] K := Fintype.linearCombination F e
  have hT : ∀ x : Fin N → F, T x = ∑ j, x j • e j := fun x =>
    Fintype.linearCombination_apply F e x
  have h_inj_hyp_76 : Function.Injective T :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp he
  let Λ : Submodule O (Fin N → F) :=
    { carrier := {x | ∀ i, T x / θ i ^ w ∈ B i}
      add_mem' := by
        intro x y hx hy i
        simpa [map_add, add_div] using (B i).add_mem (hx i) (hy i)
      zero_mem' := by intro i; simp
      smul_mem' := by
        intro o x hx i
        have := (B i).smul_mem (hx i) o
        simp only [LinearMap.map_smul_of_tower]
        rwa [smul_div_assoc] }
  have h_iff_hyp_32 : ∀ x, x ∈ Λ ↔ ∀ i, T x / θ i ^ w ∈ B i := fun x => Iff.rfl
  obtain ⟨W₀, h_step_hyp_49882⟩ := SchemesCurvesNs380.convex_measure_le_lem_4236 (K := K) O
  obtain ⟨i₀, hcov⟩ := hA.2 W₀ h_step_hyp_49882
  have hθ₀ : θ i₀ ^ w ≠ 0 := pow_ne_zero _ (hA.1 i₀).ne
  have hli : LinearIndependent F (fun j => e j / θ i₀ ^ w) := by
    have := he.map' (LinearMap.mulRight F (θ i₀ ^ w)⁻¹)
      (LinearMap.ker_eq_bot.mpr (mul_left_injective₀ (inv_ne_zero hθ₀)))
    convert this using 1
    funext j
    simp [div_eq_mul_inv]
  obtain ⟨c, hc0, hc⟩ := h_eq_hyp_1110 F K h_mem_hyp_2840 O d hO hd (B i₀) (θ i₀) (hA.1 i₀) ⟨W₀, h_step_hyp_49882, hcov⟩ N _ hli
  have hbound : ∀ x ∈ Λ, ∀ j, c * x j ∈ O := by
    intro x hx
    apply hc
    have := (h_iff_hyp_32 x).mp hx i₀
    rw [hT, Finset.sum_div] at this
    simpa [smul_div_assoc] using this
  have h_step_hyp_31388 : ∀ j, ∃ c' : F, c' ≠ 0 ∧ c' • Pi.single j 1 ∈ Λ := by
    intro j
    have hR : MatrixLinearNs2330 d w (e j) := (h_step_hyp_4060 _).mpr (Submodule.subset_span ⟨j, rfl⟩)
    have hci : ∀ i, ∃ c : O, c ≠ 0 ∧ c • (e j / θ i ^ w) ∈ B i := by
      intro i
      refine (hA.1 i).normal _ fun W hW h_mem_hyp_3230 => ?_
      obtain ⟨z, hz, a, ha, hza⟩ := hR W hW
      have hl := (hA.1 i).loc W hW h_mem_hyp_3230 z hz
      have : e j / θ i ^ w = a * (d z / θ i) ^ w := by rw [hza, div_pow, mul_div_assoc]
      rw [this]
      exact W.mul_mem _ _ ha (W.pow_mem hl w)
    choose cc h_step_hyp_42596 h_step_hyp_41928 using hci
    refine ⟨(∏ i, cc i : O), ?_, ?_⟩
    · exact_mod_cast Finset.prod_ne_zero_iff.mpr fun i _ => h_step_hyp_42596 i
    · intro i
      have val_fld_5822 : T ((∏ i, cc i : O) • Pi.single j (1 : F)) = (∏ i, cc i : O) • e j := by
        rw [LinearMap.map_smul_of_tower, hT]
        simp [Pi.single_apply]
      show T _ / θ i ^ w ∈ B i
      have mvpoly_poly_tot_deg_le_lem_206 : (∏ i, cc i : O) = cc i * ∏ i' ∈ Finset.univ.erase i, cc i' :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
      have : ((∏ i, cc i : O) : F) • Pi.single j (1 : F) =
          (∏ i, cc i : O) • Pi.single j (1 : F) := rfl
      rw [this, val_fld_5822, smul_div_assoc, mvpoly_poly_tot_deg_le_lem_206, mul_comm, mul_smul]
      exact (B i).smul_mem (h_step_hyp_41928 i) _
  let g : Λ →ₗ[O] (Fin N → O) :=
    { toFun := fun x j => ⟨c * (x : Fin N → F) j, hbound x x.2 j⟩
      map_add' := by intro x y; funext j; apply Subtype.ext; simp [mul_add]
      map_smul' := by
        intro o x; funext j; apply Subtype.ext
        simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
        change c * ((o : F) * _) = (o : F) * (c * _)
        ring }
  have hg : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext; funext j
    have := congrArg (fun f => ((f j : O) : F)) hxy
    simpa [g, hc0] using this
  obtain ⟨n', b⟩ := Submodule.basisOfPid (Pi.basisFun O (Fin N)) (LinearMap.range g)
  let h_eq_hyp_336 : Module.Basis (Fin n') O Λ := b.map (LinearEquiv.ofInjective g hg).symm
  let v : Fin n' → Fin N → F := fun k => (h_eq_hyp_336 k : Fin N → F)
  have h_mem_hyp_4258 : ∀ k, v k ∈ Λ := fun k => (h_eq_hyp_336 k).2
  have hrep : ∀ x ∈ Λ, ∃ o : Fin n' → O, x = ∑ k, ((o k : O) : F) • v k := by
    intro x hx
    refine ⟨fun k => h_eq_hyp_336.repr ⟨x, hx⟩ k, ?_⟩
    have := congrArg Subtype.val (h_eq_hyp_336.sum_repr ⟨x, hx⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    exact this.symm
  have h_step_hyp_49218 : LinearIndependent O v := h_eq_hyp_336.linearIndependent.map' Λ.subtype Λ.ker_subtype
  have h_step_hyp_31844 : LinearIndependent F v := (LinearIndependent.iff_fractionRing O F).mp h_step_hyp_49218
  have h_mem_hyp_2074 : ⊤ ≤ Submodule.span F (Set.range v) := by
    rw [← (Pi.basisFun F (Fin N)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨c', hc', hm⟩ := h_step_hyp_31388 j
    obtain ⟨o, ho⟩ := hrep _ hm
    have : Pi.single j (1 : F) = ∑ k, (c'⁻¹ * (o k : F)) • v k := by
      simp_rw [mul_smul, ← Finset.smul_sum, ← ho, smul_smul, inv_mul_cancel₀ hc', one_smul]
    rw [Pi.basisFun_apply, SetLike.mem_coe, this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hnN : n' = N := by
    have := Module.finrank_eq_card_basis (Module.Basis.mk h_step_hyp_31844 h_mem_hyp_2074)
    simpa using this.symm
  subst hnN
  refine ⟨fun k => T (v k), ?_, ?_, ?_⟩
  · exact h_step_hyp_31844.map' T (LinearMap.ker_eq_bot.mpr h_inj_hyp_76)
  · have mvpoly_poly_submodule_exists_lem_6 : Submodule.span F (Set.range fun k => T (v k)) = Submodule.span F (Set.range e) := by
      have h1 : Set.range (fun k => T (v k)) = T '' Set.range v := (Set.range_comp T v).symm ▸ rfl
      rw [h1, Submodule.span_image, top_le_iff.mp h_mem_hyp_2074, Submodule.map_top]
      exact Fintype.range_linearCombination F e
    intro φ
    rw [h_step_hyp_4060, mvpoly_poly_submodule_exists_lem_6]
  · intro a
    have hsum : ∑ j, a j • T (v j) = T (∑ k, a k • v k) := by simp [map_sum, map_smul]
    rw [hsum, ← h_iff_hyp_32]
    constructor
    · intro ha
      refine Submodule.sum_mem _ fun k _ => ?_
      have : a k • v k = (⟨a k, ha k⟩ : O) • v k := rfl
      rw [this]
      exact Λ.smul_mem _ (h_mem_hyp_4258 k)
    · intro hx k
      obtain ⟨o, ho⟩ := hrep _ hx
      have h0 : ∑ k, (a k - (o k : F)) • v k = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, ← ho, sub_self]
      have := Fintype.linearIndependent_iff.mp h_step_hyp_31844 _ h0 k
      rw [sub_eq_zero.mp this]
      exact (o k).2

end Arithmetic2.Parshin.AbelianHeightsNs112
