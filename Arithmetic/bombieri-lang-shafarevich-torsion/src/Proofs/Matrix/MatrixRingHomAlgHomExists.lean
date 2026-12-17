module
public import Proofs.Matrix.MatrixAlgHomFinset

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open AuxNs60 Matrix

namespace AuxNs5733

variable {k E : Type} [Field k] {𝒮 : AuxNs1802 k}

theorem exists_of_prime_lem_9 (p : ℕ) [Fact p.Prime] [CharP k p] {T : Type} [CommRing T] [Nontrivial T]
    [Algebra k T] (M : AuxNs400 𝒮 T) (η : E → Fin 𝒮.dim → M.fld_850) : ∃ P₀ P, auxDef_1034 M p η P₀ P := by
  obtain ⟨_, δ, h_step_16134, ϖ, hδ, hϖ, -⟩ := aux_lem_30138 aux_lem_9810 aux_lem_3967 aux_lem_6969 p k 𝒮 T M
  exact ⟨fun l f e => sumDef_46 M p l (η e) (h_step_16134 f), fun l f e i => sumDef_46 M p l (η e) (ϖ f i), δ, h_step_16134, ϖ, hδ, hϖ,
    fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩

theorem eq_zero_of_alg_hom_prime_lem (p : ℕ) [Fact p.Prime] [CharP k p] {T : Type} [CommRing T] [Nontrivial T]
    [Algebra k T] (M : AuxNs400 𝒮 T) (f : 𝒮.Frame) (aux_sym_5952 : IsUnit (M.coord (𝒮.red (𝒮.jacobian f)))) (c₀ : T)
    (c : 𝒮.Coord → T) (h : ∀ δ ϖ, AuxNs1965 p M.aux_sym_3970.base 1 δ → M.aux_sym_3970.AuxNs664 p 1 δ ϖ →
      c₀ + ∑ i, c i * δ (algebraMap _ _ (𝒮.frame f i)) = 0) : c₀ = 0 ∧ ∀ i, c i = 0 := by
  have : CharP T p := charP_of_injective_algebraMap' k p
  have : CharP M.Total p := charP_of_injective_algebraMap M.aux_sym_3970.injective p
  obtain ⟨_, δ, -, -, hδ, -, -⟩ := aux_lem_30138 aux_lem_9810 aux_lem_3967 aux_lem_6969 p k 𝒮 T M
  obtain ⟨hb, aux_sym_11019, hbf, hpf, -⟩ := aux_lem_3967 p M.fld_850 T 𝒮.Coord
    (fun i => algebraMap 𝒮.Base M.fld_850 (𝒮.frame f i)) _ (M.aux_sym_9004 f) M.aux_sym_3970.base δ hδ
  obtain ⟨J, hJ'⟩ := aux_sym_5952
  set ι : T := (↑J⁻¹ : T) ^ p
  have hι : ι * M.aux_sym_3970.base (algebraMap 𝒮.Base M.fld_850 (𝒮.jacobian f)) ^ p = 1 := by
    rw [M.alg_hom_fld_30, ← hJ', ← mul_pow, Units.inv_mul, one_pow]
  have h_step_8875 := hb.aux_lem_188 ι
  rw [hι] at h_step_8875
  obtain ⟨h_step_16134, h_step_1778⟩ := aux_lem_6969 p _ _ _ _ _ _ _ _ M.aux_sym_3970 1 _ h_step_8875
  have h₀ := h _ h_step_16134 h_step_8875 h_step_1778
  simp only [hbf, mul_zero, Finset.sum_const_zero, add_zero] at h₀
  refine ⟨h₀, fun j => ?_⟩
  have h_step_31635 := (hb.add (aux_sym_11019 j)).aux_lem_188 ι
  rw [add_zero, hι] at h_step_31635
  obtain ⟨ϖ, hϖ⟩ := aux_lem_6969 p _ _ _ _ _ _ _ _ M.aux_sym_3970 1 _ h_step_31635
  have hj := h _ ϖ h_step_31635 hϖ
  simpa [hbf, hpf, h₀, mul_ite, hι] using hj

end AuxNs5733

open AuxNs5733 in
public theorem aux_lem_13232 : AuxNs5733 := by
  intro aux_sym_6589 p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ η _
  show ∃ P₀ P, auxDef_1948 η p P₀ P
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap' k p
  obtain ⟨h_step_39831, aux_sym_8368, hg⟩ := exists_of_prime_lem_9 p 𝒜.gen η.gen.η
  have hloc : ∀ a, ∃ h_step_2962 aux_sym_6463, auxDef_1034 (𝒜.loc a) p (η.loc a).η h_step_2962 aux_sym_6463 := fun a =>
    have : Nontrivial (𝒜.Loc a) := (𝒜.res a).aux_sym_9295.domain_nontrivial
    exists_of_prime_lem_9 p (𝒜.loc a) (η.loc a).η
  choose h_step_2962 aux_sym_6463 ha using hloc
  have hcmp : ∀ a l f e, (𝒜.res a).aux_sym_9295 (h_step_2962 a l f e) = h_step_39831 l f e ∧
      ∀ i, (𝒜.res a).aux_sym_9295 (aux_sym_6463 a l f e i) = aux_sym_8368 l f e i := by
    intro a l f e
    have hbase : 𝒜.gen.aux_sym_3970.base.comp (𝒜.res a).onBase = (𝒜.res a).aux_sym_9295.comp (𝒜.loc a).aux_sym_3970.base :=
      RingHom.ext (𝒜.res a).toAuxStruct150.aux_eq_lem_3021
    have hc := eq_zero_of_alg_hom_prime_lem p 𝒜.gen f (𝒜.fld_2763 f)
      ((𝒜.res a).aux_sym_9295 (h_step_2962 a l f e) - h_step_39831 l f e) (fun i => (𝒜.res a).aux_sym_9295 (aux_sym_6463 a l f e i) - aux_sym_8368 l f e i)
      fun δ h_step_43885 hδ h_step_615 => by
        have h₁ := aux_sym_6589 p k E (𝒜.Loc a) 𝒜.Gen 𝒮 (𝒜.loc a) 𝒜.gen (𝒜.res a).toAuxStruct202 (η.loc a).η η.gen.η 1 1 1
          (h_step_2962 a) (aux_sym_6463 a) (fun b => δ ((𝒜.res a).onBase b)) h_step_43885 (ha a) (𝒜.res a).compatible
          (fun e => by simpa only [one_mul] using η.res a e) (hbase ▸ hδ.comp (𝒜.res a).onBase)
          (h_step_615.aux_sym_254 (𝒜.res a).toAuxStruct150) l f e
        have h₂ := aux_sym_6589 p k E 𝒜.Gen 𝒜.Gen 𝒮 𝒜.gen 𝒜.gen (aux_sym_2482.AuxStruct202.aux_sym_169 _) η.gen.η η.gen.η 1 1 1 h_step_39831 aux_sym_8368 δ h_step_43885 hg
          ⟨fun j => by simp [aux_sym_2482.AuxStruct202.aux_sym_169], fun l ω => by rw [aux_sym_2482.AuxStruct202.aux_eq_lem_13195]; simp [aux_sym_2482.AuxStruct202.aux_sym_169]⟩
          (fun e => by simp [aux_sym_2482.AuxStruct202.aux_sym_169]) hδ h_step_615.aux_sym_169 l f e
        simp only [(𝒜.res a).alg_hom_fld_11, (𝒜.res a).fld_1938, one_pow, one_mul] at h₁
        simp only [aux_sym_2482.AuxStruct202.aux_sym_169, RingHom.id_apply, one_pow, one_mul] at h₂
        simp only [sub_mul, Finset.sum_sub_distrib]
        linear_combination h₁ - h₂
    exact ⟨sub_eq_zero.1 hc.1, fun i => sub_eq_zero.1 (hc.2 i)⟩
  choose Q₀ h_step_38679 using fun l f e => 𝒜.aux_sym_7249 (h_step_39831 l f e) fun a => ⟨_, (hcmp a l f e).1⟩
  choose Q hQ using fun l f e i => 𝒜.aux_sym_7249 (aux_sym_8368 l f e i) fun a => ⟨_, (hcmp a l f e).2 i⟩
  refine ⟨Q₀, Q, ?_, fun a => ?_⟩
  · simp only [h_step_38679, hQ]
    exact hg
  · have h₀ : ∀ l f e, (𝒜.loc a).coord (Q₀ l f e) = h_step_2962 a l f e := fun l f e =>
      (𝒜.res a).fld_2922 (by rw [(𝒜.res a).fld_1938, h_step_38679, (hcmp a l f e).1])
    have h₁ : ∀ l f e i, (𝒜.loc a).coord (Q l f e i) = aux_sym_6463 a l f e i := fun l f e i =>
      (𝒜.res a).fld_2922 (by rw [(𝒜.res a).fld_1938, hQ, (hcmp a l f e).2 i])
    simp only [h₀, h₁]
    exact ha a

end aux_sym_5167.aux_sym_6953.AuxNs6656
