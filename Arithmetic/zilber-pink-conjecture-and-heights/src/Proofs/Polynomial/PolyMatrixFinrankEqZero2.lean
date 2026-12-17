import Mathlib
import Proofs.Polynomial.PolyMatrixDet78
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199
open LieAlgebra LieSubalgebra

theorem eq_zero_of_complex_lem_82 {V : Type*} [AddCommGroup V] [Module ℂ V] (f : Module.End ℂ V)
    (hf : f.IsSemisimple) (n : ℕ) (y : V) (hy : (f ^ n) y = 0) : f y = 0 := by
  have hp' : ∀ v ∈ LinearMap.ker (f ^ n), f v ∈ LinearMap.ker (f ^ n) := by
    intro v aux_sym_6589
    simp only [LinearMap.mem_ker] at aux_sym_6589 ⊢
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, aux_sym_6589, map_zero]
  have hp : LinearMap.ker (f ^ n) ∈ f.invtSubmodule := by
    rw [Module.End.mem_invtSubmodule]; exact fun v aux_sym_6589 => hp' v aux_sym_6589
  have key : ∀ (m : ℕ) (v : LinearMap.ker (f ^ n)), (((f.restrict hp') ^ m) v : V) = (f ^ m) v := by
    intro m
    induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [pow_succ', Module.End.mul_apply, LinearMap.restrict_coe_apply, ih, ← Module.End.mul_apply,
        ← pow_succ']
  have h0 : f.restrict hp' = 0 := by
    apply Module.End.eq_zero_of_isNilpotent_isSemisimple _ (hf.restrict hp)
    refine ⟨n, ?_⟩
    ext v
    rw [key]
    simp
  have := congrArg (fun g : Module.End ℂ (LinearMap.ker (f ^ n)) => ((g ⟨y, hy⟩ : LinearMap.ker (f ^ n)) : V)) h0
  simpa [LinearMap.restrict_coe_apply] using this

theorem complex_mem_lem_60 {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
    (x : 𝔤) (hx : (LieAlgebra.ad ℂ 𝔤 x).IsSemisimple) :
    ∃ K : LieSubalgebra ℂ 𝔤, K.IsCartanSubalgebra ∧ x ∈ K := by
  have hC : ∀ y ∈ engel ℂ x, ⁅x, y⁆ = 0 := fun y hy => by
    obtain ⟨n, hn⟩ := (mem_engel_iff ℂ x y).mp hy
    simpa using eq_zero_of_complex_lem_82 _ hx n y hn
  obtain ⟨c, hc⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ (engel ℂ x)
  have hxK : x ∈ (engel ℂ c).map (engel ℂ x).incl := by
    rw [mem_map]
    refine ⟨⟨x, self_mem_engel ℂ x⟩, (mem_engel_iff ℂ c _).mpr ⟨1, ?_⟩, rfl⟩
    apply Subtype.ext
    have h1 : ⁅x, (c : 𝔤)⁆ = 0 := hC c c.2
    simp only [pow_one, LieAlgebra.ad_apply, LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero]
    rw [← lie_skew, h1, neg_zero]
  refine ⟨(engel ℂ c).map (engel ℂ x).incl, ⟨?_, ?_⟩, hxK⟩
  · have e := LieSubalgebra.equivMapOfInjective (engel ℂ x).incl (engel ℂ c)
      (fun a b h => Subtype.ext h)
    exact e.nilpotent_iff_equiv_nilpotent.mp hc.nilpotent
  · apply le_antisymm _ (LieSubalgebra.le_normalizer _)
    intro n hn
    rw [mem_normalizer_iff] at hn
    have h1 := hn x hxK
    rw [mem_map] at h1
    obtain ⟨z, -, hz⟩ := h1
    have aux_sym_10309 : n ∈ engel ℂ x := by
      rw [mem_engel_iff]
      refine ⟨2, ?_⟩
      have h2 : ⁅x, ⁅n, x⁆⁆ = 0 := by rw [← hz]; exact hC z z.2
      rw [pow_two, Module.End.mul_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply, ← lie_skew x n, lie_neg, h2, neg_zero]
    have hnN : (⟨n, aux_sym_10309⟩ : engel ℂ x) ∈ (engel ℂ c).normalizer := by
      rw [mem_normalizer_iff]
      intro y hy
      have h3 := hn y (by rw [mem_map]; exact ⟨y, hy, rfl⟩)
      rw [mem_map] at h3
      obtain ⟨w, hw, hw'⟩ := h3
      have : w = ⁅(⟨n, aux_sym_10309⟩ : engel ℂ x), y⁆ := Subtype.ext hw'
      rw [← this]; exact hw
    rw [hc.self_normalizing] at hnN
    rw [mem_map]
    exact ⟨_, hnN, rfl⟩


section Aut
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

def finrankComplexFinsetDef_3 (e : 𝔤) : Module.End ℂ 𝔤 :=
  ∑ j ∈ Finset.range (Module.finrank ℂ 𝔤), (j.factorial : ℂ)⁻¹ • LieAlgebra.ad ℂ 𝔤 e ^ j

theorem finrank_complex_eq_zero_lem_2 (f : Module.End ℂ 𝔤) (hf : IsNilpotent f) :
    f ^ Module.finrank ℂ 𝔤 = 0 := by
  obtain ⟨m, hm⟩ := hf
  have h := Module.End.ker_pow_le_ker_pow_finrank f m
  rw [hm, LinearMap.ker_zero, top_le_iff, LinearMap.ker_eq_top] at h
  exact h

local instance h_step_39982 : Module ℚ 𝔤 := Module.compHom 𝔤 (algebraMap ℚ ℂ)

def linearMapComplexExpDef (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤 :=
  LieDerivation.exp (LieDerivation.ad ℂ 𝔤 e)
    (by rw [LieDerivation.coe_ad_apply_eq_ad_apply]; exact he)

theorem eq_of_complex_lem_225 (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (y : 𝔤) :
    linearMapComplexExpDef e he y = finrankComplexFinsetDef_3 e y := by
  unfold linearMapComplexExpDef
  rw [LieDerivation.exp_map_apply, LieDerivation.coe_ad_apply_eq_ad_apply,
    IsNilpotent.exp_eq_sum (finrank_complex_eq_zero_lem_2 _ he), finrankComplexFinsetDef_3, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply]
  show (algebraMap ℚ ℂ ((j.factorial : ℚ)⁻¹)) • ((LieAlgebra.ad ℂ 𝔤 e ^ j) y) =
    ((j.factorial : ℂ)⁻¹) • ((LieAlgebra.ad ℂ 𝔤 e ^ j) y)
  simp

def linearMapComplexListDef_2 : (w : List 𝔤) → (∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) → 𝔤 ≃ₗ⁅ℂ⁆ 𝔤
  | [], _ => LieEquiv.refl
  | e :: w, h => (linearMapComplexListDef_2 w fun a ha => h a (List.mem_cons_of_mem e ha)).trans
      (linearMapComplexExpDef e (h e List.mem_cons_self))

theorem prod_eq_of_complex_list_lem (w : List 𝔤) (h : ∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (y : 𝔤) :
    linearMapComplexListDef_2 w h y = (w.map finrankComplexFinsetDef_3).prod y := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    simp only [linearMapComplexListDef_2, LieEquiv.trans_apply, List.map_cons, List.prod_cons, Module.End.mul_apply]
    rw [eq_of_complex_lem_225, ih]

omit [FiniteDimensional ℂ 𝔤] in
theorem complex_mem_of_linear_map_lem_3 (σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) (y z : 𝔤) (hz : z ∈ LieSubalgebra.engel ℂ y) :
    σ z ∈ LieSubalgebra.engel ℂ (σ y) := by
  rw [LieSubalgebra.mem_engel_iff] at hz ⊢
  obtain ⟨n, hn⟩ := hz
  refine ⟨n, ?_⟩
  have key : ∀ m (v : 𝔤), (LieAlgebra.ad ℂ 𝔤 (σ y) ^ m) (σ v) = σ ((LieAlgebra.ad ℂ 𝔤 y ^ m) v) := by
    intro m
    induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply,
        LieAlgebra.ad_apply, LieEquiv.map_lie]
  rw [key, hn, map_zero]

theorem eq_of_complex_lem_749 (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e))
    (aux_sym_8036 : IsNilpotent (LieAlgebra.ad ℂ 𝔤 (-e))) (x : 𝔤) :
    (linearMapComplexExpDef e he).symm x = linearMapComplexExpDef (-e) aux_sym_8036 x := by
  show IsNilpotent.exp (-(LieDerivation.ad ℂ 𝔤 e).toLinearMap) x =
    IsNilpotent.exp (LieDerivation.ad ℂ 𝔤 (-e)).toLinearMap x
  rw [map_neg]; rfl

end Aut

def complexListProdDef : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra] (y : 𝔤),
  (LieSubalgebra.engel ℂ y).IsCartanSubalgebra →
  ∃ w : List 𝔤, (∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) ∧ (w.map finrankComplexFinsetDef_3).prod y ∈ H

def complexDef_254 : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [LieAlgebra.IsKilling ℂ 𝔤] (K : LieSubalgebra ℂ 𝔤) [K.IsCartanSubalgebra],
  ∃ y ∈ K, LieSubalgebra.engel ℂ y = K

theorem eq_zero_of_complex_lem_159 {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
    [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra] :
    ∀ a ∈ H, ∀ b ∈ H, ⁅a, b⁆ = 0 := fun a ha b hb =>
  congrArg Subtype.val (trivial_lie_zero H H ⟨a, ha⟩ ⟨b, hb⟩)

theorem aux_lem_14408 (hc : complexListProdDef) (hg : complexDef_254) : complexDef_83 := by
  intro 𝔤 _ _ _ _ H _ x hx
  obtain ⟨K, hK, hxK⟩ := complex_mem_lem_60 x hx
  haveI := hK
  obtain ⟨y, h_step_15471, h_step_38403⟩ := hg 𝔤 K
  obtain ⟨w, hw, hwy⟩ := hc 𝔤 H y (h_step_38403 ▸ hK)
  set σ := linearMapComplexListDef_2 w hw
  have h_step_10138 : σ y ∈ H := by rw [prod_eq_of_complex_list_lem]; exact hwy
  have hHK : ∀ h ∈ H, σ.symm h ∈ K := by
    intro h hh
    have h1 : h ∈ LieSubalgebra.engel ℂ (σ y) := by
      rw [LieSubalgebra.mem_engel_iff]
      exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact eq_zero_of_complex_lem_159 H _ h_step_10138 _ hh⟩
    have h2 := complex_mem_of_linear_map_lem_3 σ.symm (σ y) h h1
    rw [LieEquiv.symm_apply_apply, h_step_38403] at h2
    exact h2
  have h_step_31753 : ∀ k ∈ K, σ k ∈ H := by
    intro k hk
    rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := H), LieSubalgebra.mem_normalizer_iff]
    intro h hh
    have h3 : ⁅k, σ.symm h⁆ = 0 := eq_zero_of_complex_lem_159 K _ hk _ (hHK h hh)
    have h4 : ⁅σ k, h⁆ = σ ⁅k, σ.symm h⁆ := by rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply]
    rw [h4, h3, map_zero]
    exact H.zero_mem
  refine ⟨w, hw, ?_⟩
  change (w.map finrankComplexFinsetDef_3).prod x ∈ H
  rw [← prod_eq_of_complex_list_lem w hw]
  exact h_step_31753 x hxK

theorem aux_lem_15376 : complexDef_254 := by
  intro 𝔤 _ _ _ _ K _
  classical
  have hex : ∃ aux_sym_3129 : K, ∀ χ : {χ : LieModule.Weight ℂ K 𝔤 // χ.IsNonZero}, (χ.1 : K → ℂ) aux_sym_3129 ≠ 0 := by
    obtain ⟨aux_sym_3129, hy0⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
      (fun χ : {χ : LieModule.Weight ℂ K 𝔤 // χ.IsNonZero} => (χ.1.toLinear : Module.Dual ℂ K))
      (fun χ => by
        by_contra hc
        push Not at hc
        exact χ.2 (by ext x; exact hc x))
    exact ⟨aux_sym_3129, fun χ => hy0 χ⟩
  obtain ⟨aux_sym_3129, hy0⟩ := hex
  refine ⟨(aux_sym_3129 : 𝔤), aux_sym_3129.2, ?_⟩
  apply le_antisymm
  · intro z hz
    obtain ⟨n, hn⟩ := (LieSubalgebra.mem_engel_iff ℂ (aux_sym_3129 : 𝔤) z).mp hz
    have hT : LieModule.toEnd ℂ K 𝔤 aux_sym_3129 = LieAlgebra.ad ℂ 𝔤 (aux_sym_3129 : 𝔤) := by
      ext v; simp
    have h_step_18726 : z ∈ LieModule.genWeightSpaceOf 𝔤 (0 : ℂ) aux_sym_3129 := by
      rw [LieModule.mem_genWeightSpaceOf]
      exact ⟨n, by simpa [hT] using hn⟩
    have htop : z ∈ ⨆ χ : K → ℂ, LieModule.genWeightSpace 𝔤 χ := by
      rw [LieModule.iSup_genWeightSpace_eq_top]; exact LieSubmodule.mem_top z
    rw [iSup_split_single _ (0 : K → ℂ)] at htop
    have hB : (⨆ (χ : K → ℂ) (_ : χ ≠ 0), LieModule.genWeightSpace 𝔤 χ) ≤
        ⨆ (μ : ℂ) (_ : μ ≠ 0), LieModule.genWeightSpaceOf 𝔤 μ aux_sym_3129 := by
      refine iSup₂_le fun χ hχ => ?_
      by_cases hb : LieModule.genWeightSpace 𝔤 χ = ⊥
      · rw [hb]; exact bot_le
      · have aux_sym_8036 : χ aux_sym_3129 ≠ 0 := hy0 ⟨⟨χ, hb⟩, fun h => hχ h⟩
        exact (LieModule.genWeightSpace_le_genWeightSpaceOf 𝔤 aux_sym_3129 χ).trans
          (le_iSup₂_of_le (χ aux_sym_3129) aux_sym_8036 le_rfl)
    obtain ⟨a, ha, b, hb, hab⟩ := (LieSubmodule.mem_sup _ _ z).mp htop
    have ha0 : a ∈ LieModule.genWeightSpaceOf 𝔤 (0 : ℂ) aux_sym_3129 := by
      have := LieModule.genWeightSpace_le_genWeightSpaceOf 𝔤 aux_sym_3129 (0 : K → ℂ) ha
      simpa using this
    have aux_sym_989 : b ∈ LieModule.genWeightSpaceOf 𝔤 (0 : ℂ) aux_sym_3129 := by
      have : b = z - a := by rw [← hab]; abel
      rw [this]; exact sub_mem h_step_18726 ha0
    have hdis := (LieModule.iSupIndep_genWeightSpaceOf ℂ K 𝔤 aux_sym_3129) (0 : ℂ)
    have hb' : b = 0 := by
      have := hdis.le_bot ((LieSubmodule.mem_inf _ _ b).mpr ⟨aux_sym_989, hB hb⟩)
      simpa using this
    have hza : z = a := by rw [← hab, hb', add_zero]
    rw [hza]
    have h0 := LieAlgebra.rootSpace_zero_eq ℂ 𝔤 K
    have : a ∈ LieAlgebra.rootSpace K (0 : K → ℂ) := ha
    rw [h0] at this
    exact this
  · intro h hh
    rw [LieSubalgebra.mem_engel_iff]
    exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact eq_zero_of_complex_lem_159 K _ aux_sym_3129.2 _ hh⟩

theorem aux_lem_28629 (hc : complexListProdDef) : complexDef_83 := aux_lem_14408 hc aux_lem_15376

section Analytic
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

def finrankLinearMapComplexDef_2 : 𝔤 ≃ₗ[ℂ] (Fin (Module.finrank ℂ 𝔤) → ℂ) := (Module.finBasis ℂ 𝔤).equivFun

def finrankLinearMapComplexDef (A : Module.End ℂ 𝔤) :
    (Fin (Module.finrank ℂ 𝔤) → ℂ) →L[ℂ] (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
  LinearMap.toContinuousLinearMap
    ((finrankLinearMapComplexDef_2.toLinearMap ∘ₗ A) ∘ₗ (finrankLinearMapComplexDef_2 (𝔤 := 𝔤)).symm.toLinearMap)

theorem eq_of_finrank_complex_lem (A : Module.End ℂ 𝔤) (v : Fin (Module.finrank ℂ 𝔤) → ℂ) :
    finrankLinearMapComplexDef A v = finrankLinearMapComplexDef_2 (A (finrankLinearMapComplexDef_2.symm v)) := rfl

theorem eq_of_complex_lem_654 (A B : Module.End ℂ 𝔤) : finrankLinearMapComplexDef (A * B) = finrankLinearMapComplexDef A * finrankLinearMapComplexDef B := by
  ext1 v; simp [eq_of_finrank_complex_lem]

theorem complex_eq_lem_181 : finrankLinearMapComplexDef (1 : Module.End ℂ 𝔤) = 1 := by
  ext1 v; simp [eq_of_finrank_complex_lem]

theorem prod_eq_of_complex_list_lem_2 (l : List (Module.End ℂ 𝔤)) : finrankLinearMapComplexDef l.prod = (l.map finrankLinearMapComplexDef).prod := by
  induction l with
  | nil => simp [complex_eq_lem_181]
  | cons a l ih => simp [eq_of_complex_lem_654, ih]

theorem sum_eq_of_complex_finset_lem_3 (s : Finset ℕ) (c : ℕ → ℂ) (A : ℕ → Module.End ℂ 𝔤) :
    finrankLinearMapComplexDef (∑ j ∈ s, c j • A j) = ∑ j ∈ s, c j • finrankLinearMapComplexDef (A j) := by
  ext1 v; simp [eq_of_finrank_complex_lem, map_sum, map_smul]

end Analytic

theorem complex_finset_mem_of_norm_lem {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (N : ℕ) (hN : 2 ≤ N)
    (A : ℕ → W) :
    HasStrictDerivAt (fun c : ℂ => ∑ j ∈ Finset.range N, (c ^ j * (j.factorial : ℂ)⁻¹) • A j)
      (A 1) 0 := by
  have h := HasStrictDerivAt.sum (u := Finset.range N) (x := (0 : ℂ))
    (A := fun j c => (c ^ j * (j.factorial : ℂ)⁻¹) • A j)
    (fun j _ => ((hasStrictDerivAt_pow j (0 : ℂ)).mul_const ((j.factorial : ℂ)⁻¹)).smul_const (A j))
  have hf : (∑ i ∈ Finset.range N, fun c : ℂ => (c ^ i * (i.factorial : ℂ)⁻¹) • A i) =
      fun c : ℂ => ∑ j ∈ Finset.range N, (c ^ j * (j.factorial : ℂ)⁻¹) • A j := by
    funext c; simp [Finset.sum_apply]
  rw [hf] at h
  refine h.congr_deriv ?_
  rw [Finset.sum_eq_single 1]
  · simp
  · intro j _ hj
    rcases j with _ | _ | j
    · simp
    · exact absurd rfl hj
    · simp
  · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

theorem sum_prod_of_complex_lem_10 {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℂ 𝔸] {ι : Type*} (l : List ι) (f : ι → P → 𝔸) (f' : ι → P →L[ℂ] 𝔸) (x : P)
    (h1 : ∀ i, f i x = 1) (hd : ∀ i, HasStrictFDerivAt (f i) (f' i) x) :
    HasStrictFDerivAt (fun p => (l.map fun i => f i p).prod) (l.map f').sum x := by
  induction l with
  | nil => simpa using hasStrictFDerivAt_const (1 : 𝔸) x
  | cons i l ih =>
    have hg : (l.map fun i => f i x).prod = 1 := by
      rw [List.prod_eq_one]; intro a ha; obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha; exact h1 j
    have h := (hd i).mul' ih
    rw [h1 i, hg, one_smul] at h
    have hf : (fun p => ((i :: l).map fun i => f i p).prod) =
        (f i * fun p => (l.map fun i => f i p).prod) := by
      funext p; simp
    rw [hf]
    refine h.congr_fderiv ?_
    rw [List.map_cons, List.sum_cons, add_comm]
    congr 1
    ext1 v; simp

section h_step_5356
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

theorem finrank_complex_eq_lem_13 (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (c : ℂ) :
    finrankComplexFinsetDef_3 (c • e) = ∑ j ∈ Finset.range (Module.finrank ℂ 𝔤 + 1 + 1),
      (c ^ j * (j.factorial : ℂ)⁻¹) • LieAlgebra.ad ℂ 𝔤 e ^ j := by
  unfold finrankComplexFinsetDef_3
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have h0 := finrank_complex_eq_zero_lem_2 _ he
  have h1 : LieAlgebra.ad ℂ 𝔤 e ^ (Module.finrank ℂ 𝔤 + 1) = 0 := by rw [pow_succ, h0, zero_mul]
  rw [h0, h1, smul_zero, smul_zero, add_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_pow, smul_smul, mul_comm]

omit [FiniteDimensional ℂ 𝔤] in
theorem complex_lem_251 (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (c : ℂ) :
    IsNilpotent (LieAlgebra.ad ℂ 𝔤 (c • e)) := by
  obtain ⟨k, hk⟩ := he
  exact ⟨k, by rw [map_smul, smul_pow, hk, smul_zero]⟩

theorem eq_of_complex_lem_599 (A : Module.End ℂ 𝔤) (z : 𝔤) : finrankLinearMapComplexDef_2 (A z) = finrankLinearMapComplexDef A (finrankLinearMapComplexDef_2 z) := by
  rw [eq_of_finrank_complex_lem, LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 1000000 in
theorem complex_nhds_eq_lem_3 [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra]
    (h0 : 𝔤) (aux_sym_8602 : h0 ∈ H) (hreg : LieSubalgebra.engel ℂ h0 = H) :
    finrankLinearMapComplexDef_2 '' {v : 𝔤 | ∃ w : List 𝔤, (∀ a ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 a)) ∧
      ∃ z ∈ H, v = (w.map finrankComplexFinsetDef_3).prod z} ∈ nhds (finrankLinearMapComplexDef_2 h0) := by
  classical
  let ι := {χ : LieModule.Weight ℂ H 𝔤 // χ.IsNonZero}
  let _ : Fintype ι := Fintype.ofFinite ι
  have hex : ∀ i : ι, ∃ x ∈ LieAlgebra.rootSpace H (i.1 : H → ℂ), x ≠ 0 :=
    fun i => i.1.exists_ne_zero
  choose e h_step_10860 h_step_52456 using hex
  have hχ : ∀ i : ι, (i.1 : H → ℂ) ≠ 0 := fun i h => i.2 h
  have hnil : ∀ i, IsNilpotent (LieAlgebra.ad ℂ 𝔤 (e i)) := fun i =>
    LieAlgebra.isNilpotent_ad_of_mem_rootSpace (H := H) (hχ i) (h_step_10860 i)
  have h_step_42392 : ∀ i : ι, ⁅e i, h0⁆ = -((i.1 : H → ℂ) ⟨h0, aux_sym_8602⟩) • e i := fun i => by
    have h := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (h_step_10860 i) ⟨h0, aux_sym_8602⟩
    change ⁅h0, e i⁆ = _ at h
    rw [← lie_skew, h, neg_smul]
  have aux_sym_1515 : ∀ i : ι, (i.1 : H → ℂ) ⟨h0, aux_sym_8602⟩ ≠ 0 := by
    intro i hi
    have h1 : e i ∈ LieSubalgebra.engel ℂ h0 := by
      rw [LieSubalgebra.mem_engel_iff]
      refine ⟨1, ?_⟩
      rw [pow_one, LieAlgebra.ad_apply, ← lie_skew, h_step_42392 i, hi, neg_zero, zero_smul, neg_zero]
    rw [hreg] at h1
    have h2 : e i ∈ LieAlgebra.rootSpace H (0 : H → ℂ) := by
      rw [LieAlgebra.rootSpace_zero_eq ℂ 𝔤 H]; exact h1
    have hd : Disjoint (LieModule.genWeightSpace 𝔤 (i.1 : H → ℂ))
        (LieModule.genWeightSpace 𝔤 (0 : H → ℂ)) :=
      (LieModule.iSupIndep_genWeightSpace ℂ H 𝔤).pairwiseDisjoint (hχ i)
    have := hd.le_bot ((LieSubmodule.mem_inf _ _ _).mpr ⟨h_step_10860 i, h2⟩)
    exact h_step_52456 i (by simpa using this)
  let n := Module.finrank ℂ 𝔤
  let l := (Finset.univ : Finset ι).toList
  let b := Module.finBasis ℂ H
  let m := Module.finrank ℂ H
  obtain ⟨h_step_9413, h_step_45035⟩ : ∃ h_step_9413 : ι → ℂ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)), h_step_9413 = fun i c =>
      ∑ j ∈ Finset.range (n + 1 + 1), (c ^ j * (j.factorial : ℂ)⁻¹) •
        finrankLinearMapComplexDef (LieAlgebra.ad ℂ 𝔤 (e i) ^ j) := ⟨_, rfl⟩
  have hfexp : ∀ i c, h_step_9413 i c = finrankLinearMapComplexDef (finrankComplexFinsetDef_3 (c • e i)) := fun i c => by
    rw [h_step_45035, finrank_complex_eq_lem_13 (e i) (hnil i) c, sum_eq_of_complex_finset_lem_3]
  have h_step_22135 : ∀ i, h_step_9413 i 0 = 1 := fun i => by
    rw [h_step_45035]
    dsimp only
    rw [Finset.sum_eq_single 0]
    · simp [complex_eq_lem_181]
    · intro j _ hj; simp [zero_pow hj]
    · intro h; simp at h
  let aux_sym_1288 : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ) := LinearMap.toContinuousLinearMap
    (finrankLinearMapComplexDef_2.toLinearMap ∘ₗ H.toSubmodule.subtype ∘ₗ b.equivFun.symm.toLinearMap)
  let F : (ι → ℂ) × (Fin m → ℂ) → (Fin n → ℂ) := fun p =>
    (l.map fun i => h_step_9413 i (p.1 i)).prod (finrankLinearMapComplexDef_2 (h0 + ((b.equivFun.symm p.2 : H) : 𝔤)))
  have h_step_5657 : ∀ p, F p ∈ finrankLinearMapComplexDef_2 '' {v : 𝔤 | ∃ w : List 𝔤, (∀ a ∈ w,
      IsNilpotent (LieAlgebra.ad ℂ 𝔤 a)) ∧ ∃ z ∈ H, v = (w.map finrankComplexFinsetDef_3).prod z} := by
    intro p
    refine ⟨((l.map fun i => p.1 i • e i).map finrankComplexFinsetDef_3).prod (h0 + ((b.equivFun.symm p.2 : H) : 𝔤)),
      ⟨l.map fun i => p.1 i • e i, ?_, _, H.add_mem aux_sym_8602 (b.equivFun.symm p.2).2, rfl⟩, ?_⟩
    · intro a ha
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      exact complex_lem_251 _ (hnil i) _
    · rw [eq_of_complex_lem_599, prod_eq_of_complex_list_lem_2, List.map_map, List.map_map]
      simp only [F, hfexp, Function.comp_def]
  obtain ⟨f', hf'⟩ : ∃ f' : ι → ((ι → ℂ) × (Fin m → ℂ)) →L[ℂ] ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)),
      f' = fun i =>
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (finrankLinearMapComplexDef (LieAlgebra.ad ℂ 𝔤 (e i) ^ 1))).comp
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))) :=
    ⟨_, rfl⟩
  have aux_sym_1538 : ∀ i, HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) => h_step_9413 i (p.1 i)) (f' i) 0 := by
    intro i
    have hg := complex_finset_mem_of_norm_lem (W := (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (n + 1 + 1) (by omega)
      (fun j => finrankLinearMapComplexDef (LieAlgebra.ad ℂ 𝔤 (e i) ^ j))
    have hf : HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) => p.1 i)
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))) 0 :=
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))).hasStrictFDerivAt
    rw [h_step_45035, hf']
    exact HasStrictFDerivAt.comp (0 : (ι → ℂ) × (Fin m → ℂ)) (hasStrictDerivAt_iff_hasStrictFDerivAt.mp hg) hf
  have aux_sym_8200 : HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) => (l.map fun i => h_step_9413 i (p.1 i)).prod)
      (l.map f').sum 0 :=
    sum_prod_of_complex_lem_10 l (fun i p => h_step_9413 i (p.1 i)) f' (0 : (ι → ℂ) × (Fin m → ℂ)) (fun i => h_step_22135 i) aux_sym_1538
  have hu : HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) =>
      finrankLinearMapComplexDef_2 (h0 + ((b.equivFun.symm p.2 : H) : 𝔤)))
      (aux_sym_1288.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))) 0 := by
    have : (fun p : (ι → ℂ) × (Fin m → ℂ) => finrankLinearMapComplexDef_2 (h0 + ((b.equivFun.symm p.2 : H) : 𝔤))) =
        fun p => finrankLinearMapComplexDef_2 h0 + (aux_sym_1288.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))) p := by
      funext p; rw [map_add]; rfl
    rw [this]
    exact ((aux_sym_1288.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))).hasStrictFDerivAt).const_add _
  have hF := aux_sym_8200.clm_apply hu
  have hc0 : ∀ i, h_step_9413 i ((0 : (ι → ℂ) × (Fin m → ℂ)).1 i) = 1 := fun i => h_step_22135 i
  let G' : ((ι → ℂ) × (Fin m → ℂ)) →L[ℂ] (Fin n → ℂ) :=
    aux_sym_1288.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ)) +
      (∑ k, (ContinuousLinearMap.proj k).smulRight (finrankLinearMapComplexDef_2 ⁅e k, h0⁆)).comp
        (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))
  have h_step_28970 : ∀ t s, G' (t, s) = aux_sym_1288 s + ∑ k, t k • finrankLinearMapComplexDef_2 ⁅e k, h0⁆ := fun t s => by
    simp [G']
  have heq : ((fun p : (ι → ℂ) × (Fin m → ℂ) => (l.map fun i => h_step_9413 i (p.1 i)).prod) 0).comp
      (aux_sym_1288.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))) +
      ((l.map f').sum).flip (finrankLinearMapComplexDef_2 (h0 + ((b.equivFun.symm (0 : (ι → ℂ) × (Fin m → ℂ)).2 : H) : 𝔤)))
      = G' := by
    refine ContinuousLinearMap.ext fun p => ?_
    obtain ⟨t, s⟩ := p
    rw [h_step_28970]
    simp only [hc0, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, l, Finset.sum_map_toList, hf']
    simp
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eq_of_finrank_complex_lem, LinearEquiv.symm_apply_apply, LieAlgebra.ad_apply]
  have aux_sym_4641 := hF.congr_fderiv heq
  have hH : ∀ z ∈ H, finrankLinearMapComplexDef_2 z ∈ LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ)) := fun z hz =>
    ⟨(0, b.equivFun ⟨z, hz⟩), by
      change G' (0, b.equivFun ⟨z, hz⟩) = finrankLinearMapComplexDef_2 z
      rw [h_step_28970]; simp [aux_sym_1288]⟩
  have hE : ∀ i, finrankLinearMapComplexDef_2 (e i) ∈ LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ)) := fun i => by
    refine ⟨(Pi.single i (-((i.1 : H → ℂ) ⟨h0, aux_sym_8602⟩))⁻¹, 0), ?_⟩
    change G' (Pi.single i (-((i.1 : H → ℂ) ⟨h0, aux_sym_8602⟩))⁻¹, 0) = finrankLinearMapComplexDef_2 (e i)
    rw [h_step_28970]
    simp only [map_zero, zero_add]
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, h_step_42392 i, map_smul, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr (aux_sym_1515 i)),
        one_smul]
    · intro k _ hk; rw [Pi.single_eq_of_ne hk, zero_smul]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hsurj : LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨g, rfl⟩ := finrankLinearMapComplexDef_2.surjective v
    let aux_sym_8368 : Submodule ℂ 𝔤 := (LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ))).comap (finrankLinearMapComplexDef_2 : 𝔤 ≃ₗ[ℂ] _).toLinearMap
    suffices g ∈ aux_sym_8368 from this
    have hle : ∀ χ : LieModule.Weight ℂ H 𝔤, (LieModule.genWeightSpace 𝔤 χ : Submodule ℂ 𝔤) ≤ aux_sym_8368 := by
      intro χ x hx
      by_cases hz : χ.IsZero
      · have h_step_51736 : (χ : H → ℂ) = 0 := hz
        have hx' : x ∈ LieAlgebra.rootSpace H (0 : H → ℂ) := by rw [← h_step_51736]; exact hx
        rw [LieAlgebra.rootSpace_zero_eq ℂ 𝔤 H] at hx'
        exact hH x hx'
      · let i : ι := ⟨χ, hz⟩
        have hfr := LieAlgebra.IsKilling.finrank_rootSpace_eq_one χ hz
        obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨e i, h_step_10860 i⟩ : LieAlgebra.rootSpace H χ)
          (fun h => h_step_52456 i (congrArg Subtype.val h))).mp hfr ⟨x, hx⟩
        have hxc : x = c • e i := (congrArg Subtype.val hc).symm
        show finrankLinearMapComplexDef_2 x ∈ LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ))
        rw [hxc, map_smul]
        exact Submodule.smul_mem _ c (hE i)
    have htop : (⨆ χ : LieModule.Weight ℂ H 𝔤, (LieModule.genWeightSpace 𝔤 χ : Submodule ℂ 𝔤)) = ⊤ :=
      LieSubmodule.iSup_toSubmodule_eq_top.mpr (LieModule.iSup_genWeightSpace_eq_top' ℂ H 𝔤)
    have : (⊤ : Submodule ℂ 𝔤) ≤ aux_sym_8368 := htop ▸ iSup_le hle
    exact this Submodule.mem_top
  have aux_sym_5060 := aux_sym_4641.map_nhds_eq_of_surj hsurj
  have hmem := Filter.image_mem_map (m := fun p : (ι → ℂ) × (Fin m → ℂ) =>
    (l.map fun i => h_step_9413 i (p.1 i)).prod (finrankLinearMapComplexDef_2 (h0 + ((b.equivFun.symm p.2 : H) : 𝔤))))
    (Filter.univ_mem (f := nhds (0 : (ι → ℂ) × (Fin m → ℂ))))
  rw [aux_sym_5060] at hmem
  have h_step_46732 : (l.map fun i => h_step_9413 i ((0 : (ι → ℂ) × (Fin m → ℂ)).1 i)).prod
      (finrankLinearMapComplexDef_2 (h0 + ((b.equivFun.symm (0 : (ι → ℂ) × (Fin m → ℂ)).2 : H) : 𝔤))) = finrankLinearMapComplexDef_2 h0 := by
    simp [h_step_22135]
  rw [h_step_46732] at hmem
  refine Filter.mem_of_superset hmem ?_
  rintro _ ⟨p, -, rfl⟩
  exact h_step_5657 p
end h_step_5356

section Core
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

theorem list_eq_of_complex_lem (w₁ w₂ : List 𝔤) (h : ∀ e ∈ w₁ ++ w₂, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e))
    (x : 𝔤) : linearMapComplexListDef_2 (w₁ ++ w₂) h x = linearMapComplexListDef_2 w₁ (fun e he => h e (List.mem_append_left _ he))
      (linearMapComplexListDef_2 w₂ (fun e he => h e (List.mem_append_right _ he)) x) := by
  rw [prod_eq_of_complex_list_lem, prod_eq_of_complex_list_lem, prod_eq_of_complex_list_lem, List.map_append, List.prod_append,
    Module.End.mul_apply]

def linearMapComplexListDef_3 (σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) : Prop :=
  ∃ (w : List 𝔤) (h : ∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)), ∀ x, σ x = linearMapComplexListDef_2 w h x

theorem of_linear_map_complex_lem {σ τ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤} (hσ : linearMapComplexListDef_3 σ) (h : ∀ x, τ x = σ x) : linearMapComplexListDef_3 τ := by
  obtain ⟨w, hw, e⟩ := hσ
  exact ⟨w, hw, fun x => (h x).trans (e x)⟩

theorem of_linear_map_complex_lem_17 {σ τ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤} (hσ : linearMapComplexListDef_3 σ) (hτ : linearMapComplexListDef_3 τ) : linearMapComplexListDef_3 (σ.trans τ) := by
  obtain ⟨w₁, h₁, e₁⟩ := hσ
  obtain ⟨w₂, h₂, e₂⟩ := hτ
  refine ⟨w₂ ++ w₁, fun e he => (List.mem_append.mp he).elim (h₂ e) (h₁ e), fun x => ?_⟩
  rw [list_eq_of_complex_lem, LieEquiv.trans_apply, e₁, e₂]

theorem of_complex_list_lem_7 (w : List 𝔤) (h : ∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) :
    linearMapComplexListDef_3 (linearMapComplexListDef_2 w h).symm := by
  induction w with
  | nil => exact ⟨[], fun e he => by simp at he, fun x => rfl⟩
  | cons e w ih =>
    have he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e) := h e List.mem_cons_self
    have aux_sym_8036 : IsNilpotent (LieAlgebra.ad ℂ 𝔤 (-e)) := by
      obtain ⟨k, hk⟩ := he; exact ⟨k, by rw [map_neg, neg_pow, hk, mul_zero]⟩
    have h1 : linearMapComplexListDef_3 (linearMapComplexExpDef e he).symm :=
      ⟨[-e], fun a ha => by rw [List.mem_singleton.mp ha]; exact aux_sym_8036, fun x => by
        rw [eq_of_complex_lem_749 e he aux_sym_8036]; rfl⟩
    exact of_linear_map_complex_lem (of_linear_map_complex_lem_17 h1 (ih _)) fun x => rfl

theorem of_linear_map_complex_lem_7 {σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤} (hσ : linearMapComplexListDef_3 σ) : linearMapComplexListDef_3 σ.symm := by
  obtain ⟨w, h, e⟩ := hσ
  have : σ = linearMapComplexListDef_2 w h := LieEquiv.ext e
  subst this
  exact of_complex_list_lem_7 w h

def linearMapComplexDef_19 (L : LieSubalgebra ℂ 𝔤) : Set 𝔤 := {v | ∃ σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤, linearMapComplexListDef_3 σ ∧ σ v ∈ L}

theorem complex_iff_of_linear_map_lem [LieAlgebra.IsKilling ℂ 𝔤] (L : LieSubalgebra ℂ 𝔤) [L.IsCartanSubalgebra]
    (σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) (v : 𝔤) (aux_sym_6589 : σ v ∈ L) (hc : (LieSubalgebra.engel ℂ v).IsCartanSubalgebra)
    (x : 𝔤) : x ∈ LieSubalgebra.engel ℂ v ↔ σ x ∈ L := by
  have h_step_36575 : ∀ h ∈ L, σ.symm h ∈ LieSubalgebra.engel ℂ v := by
    intro h hh
    have h1 : h ∈ LieSubalgebra.engel ℂ (σ v) := by
      rw [LieSubalgebra.mem_engel_iff]
      exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact eq_zero_of_complex_lem_159 L _ aux_sym_6589 _ hh⟩
    have h2 := complex_mem_of_linear_map_lem_3 σ.symm (σ v) h h1
    rwa [LieEquiv.symm_apply_apply] at h2
  constructor
  · intro hx
    rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := L), LieSubalgebra.mem_normalizer_iff]
    intro h hh
    have h3 : ⁅x, σ.symm h⁆ = 0 := by
      haveI := hc
      exact eq_zero_of_complex_lem_159 (LieSubalgebra.engel ℂ v) _ hx _ (h_step_36575 h hh)
    have h4 : ⁅σ x, h⁆ = σ ⁅x, σ.symm h⁆ := by rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply]
    rw [h4, h3, map_zero]; exact L.zero_mem
  · intro hx
    have := h_step_36575 _ hx
    rwa [LieEquiv.symm_apply_apply] at this

theorem complex_lem_109 (x : 𝔤) (hx : LieAlgebra.IsRegular ℂ x) :
    (LieSubalgebra.engel ℂ x).IsCartanSubalgebra := by
  have h : (Module.finrank ℂ 𝔤 : Cardinal) ≤ Cardinal.mk ℂ :=
    Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.mp inferInstance)
  refine ⟨?_, LieSubalgebra.normalizer_engel _ _⟩
  apply LieSubalgebra.isNilpotent_of_forall_le_engel
  intro y hy
  set aux_sym_2678 : {LieSubalgebra.engel ℂ z | z ∈ LieSubalgebra.engel ℂ x} :=
    ⟨LieSubalgebra.engel ℂ x, x, LieSubalgebra.self_mem_engel _ _, rfl⟩
  suffices IsBot aux_sym_2678 from @this ⟨LieSubalgebra.engel ℂ y, y, hy, rfl⟩
  apply LieAlgebra.engel_isBot_of_isMin h (LieSubalgebra.engel ℂ x) aux_sym_2678 le_rfl
  rintro ⟨_, y, hy, rfl⟩ hyx
  suffices Module.finrank ℂ (LieSubalgebra.engel ℂ x) ≤ Module.finrank ℂ (LieSubalgebra.engel ℂ y) by
    suffices LieSubalgebra.engel ℂ y = LieSubalgebra.engel ℂ x from this.ge
    apply LieSubalgebra.toSubmodule_injective
    exact Submodule.eq_of_le_of_finrank_le hyx this
  rw [(LieAlgebra.isRegular_iff_finrank_engel_eq_rank ℂ x).mp hx]
  apply LieAlgebra.rank_le_finrank_engel

theorem nhds_mem_of_complex_lem_5 [LieAlgebra.IsKilling ℂ 𝔤] (L : LieSubalgebra ℂ 𝔤) [L.IsCartanSubalgebra] (v : 𝔤)
    (aux_sym_6589 : v ∈ linearMapComplexDef_19 L) (hc : (LieSubalgebra.engel ℂ v).IsCartanSubalgebra) :
    finrankLinearMapComplexDef_2 '' linearMapComplexDef_19 L ∈ nhds (finrankLinearMapComplexDef_2 v) := by
  obtain ⟨σ, hσ, h_step_19508⟩ := aux_sym_6589
  have hz : LieSubalgebra.engel ℂ (σ v) = L := by
    ext x
    constructor
    · intro hx
      have h1 := complex_mem_of_linear_map_lem_3 σ.symm (σ v) x hx
      rw [LieEquiv.symm_apply_apply] at h1
      have := (complex_iff_of_linear_map_lem L σ v h_step_19508 hc _).mp h1
      rwa [LieEquiv.apply_symm_apply] at this
    · intro hx
      rw [LieSubalgebra.mem_engel_iff]
      exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact eq_zero_of_complex_lem_159 L _ h_step_19508 _ hx⟩
  have h0 := complex_nhds_eq_lem_3 L (σ v) h_step_19508 hz
  have hsub : {v : 𝔤 | ∃ w : List 𝔤, (∀ a ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 a)) ∧
      ∃ z ∈ L, v = (w.map finrankComplexFinsetDef_3).prod z} ⊆ linearMapComplexDef_19 L := by
    rintro _ ⟨w, hw, z, h_step_45742, rfl⟩
    refine ⟨(linearMapComplexListDef_2 w hw).symm, of_complex_list_lem_7 w hw, ?_⟩
    rw [← prod_eq_of_complex_list_lem w hw, LieEquiv.symm_apply_apply]; exact h_step_45742
  have h1 : finrankLinearMapComplexDef_2 '' linearMapComplexDef_19 L ∈ nhds (finrankLinearMapComplexDef_2 (σ v)) :=
    Filter.mem_of_superset h0 (Set.image_mono hsub)
  let T : (Fin (Module.finrank ℂ 𝔤) → ℂ) ≃L[ℂ] (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
    ((finrankLinearMapComplexDef_2.symm.trans σ.symm.toLinearEquiv).trans finrankLinearMapComplexDef_2).toContinuousLinearEquiv
  have hT : ∀ u, T (finrankLinearMapComplexDef_2 u) = finrankLinearMapComplexDef_2 (σ.symm u) := fun u => by
    simp [T]
  have h2 : T '' (finrankLinearMapComplexDef_2 '' linearMapComplexDef_19 L) ∈ nhds (T (finrankLinearMapComplexDef_2 (σ v))) :=
    T.toHomeomorph.isOpenMap.image_mem_nhds h1
  rw [hT, LieEquiv.symm_apply_apply] at h2
  refine Filter.mem_of_superset h2 ?_
  rintro _ ⟨_, ⟨u, ⟨τ, hτ, h_step_11749⟩, rfl⟩, rfl⟩
  refine ⟨σ.symm u, ⟨σ.trans τ, of_linear_map_complex_lem_17 hσ hτ, ?_⟩, (hT u).symm⟩
  rw [LieEquiv.trans_apply, LieEquiv.apply_symm_apply]; exact h_step_11749

end Core

section Line
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

theorem complex_coeff_iff_lem (x : 𝔤) : LieAlgebra.IsRegular ℂ x ↔
    (LieAlgebra.ad ℂ 𝔤 x).charpoly.coeff (LieAlgebra.rank ℂ 𝔤) ≠ 0 := by
  rw [LieAlgebra.isRegular_iff_natTrailingDegree_charpoly_eq_rank]
  have hle := LieAlgebra.rank_le_natTrailingDegree_charpoly_ad ℂ x
  constructor
  · intro h
    rw [← h]
    exact mt Polynomial.trailingCoeff_eq_zero.mp (LinearMap.charpoly_monic _).ne_zero
  · intro h
    exact le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero h) hle

theorem poly_complex_eq_lem_16 (a d : 𝔤) (k : ℕ) : ∃ q : Polynomial ℂ, ∀ τ : ℂ,
    q.eval τ = (LieAlgebra.ad ℂ 𝔤 (τ • d + a)).charpoly.coeff k := by
  classical
  let b := Module.finBasis ℂ 𝔤
  let A := LinearMap.toMatrix b b (LieAlgebra.ad ℂ 𝔤 a)
  let D := LinearMap.toMatrix b b (LieAlgebra.ad ℂ 𝔤 d)
  let MX : Matrix (Fin (Module.finrank ℂ 𝔤)) (Fin (Module.finrank ℂ 𝔤)) (Polynomial ℂ) :=
    A.map (Polynomial.C (R := ℂ)) + (Polynomial.X : Polynomial ℂ) • D.map (Polynomial.C (R := ℂ))
  refine ⟨MX.charpoly.coeff k, fun τ => ?_⟩
  have h1 : MX.map (Polynomial.evalRingHom τ) =
      LinearMap.toMatrix b b (LieAlgebra.ad ℂ 𝔤 (τ • d + a)) := by
    rw [map_add, map_smul, map_add (LinearMap.toMatrix b b), map_smul]
    ext i j
    simp [MX, A, D]
    ring
  rw [← LinearMap.charpoly_toMatrix (LieAlgebra.ad ℂ 𝔤 (τ • d + a)) b, ← h1, Matrix.charpoly_map,
    Polynomial.coeff_map]
  rfl

theorem complex_mem_of_finrank_nhds_lem (a b : 𝔤) (hb : LieAlgebra.IsRegular ℂ b)
    (N : Set (Fin (Module.finrank ℂ 𝔤) → ℂ)) (hN : N ∈ nhds (finrankLinearMapComplexDef_2 a)) :
    ∃ τ : ℂ, LieAlgebra.IsRegular ℂ (τ • (b - a) + a) ∧ finrankLinearMapComplexDef_2 (τ • (b - a) + a) ∈ N := by
  obtain ⟨q, h_step_12378⟩ := poly_complex_eq_lem_16 a (b - a) (LieAlgebra.rank ℂ 𝔤)
  have aux_sym_1386 : q.eval 1 ≠ 0 := by
    rw [h_step_12378, one_smul, sub_add_cancel]; exact (complex_coeff_iff_lem b).mp hb
  have hq : q ≠ 0 := by intro h; rw [h] at aux_sym_1386; simp at aux_sym_1386
  have hfin := Polynomial.finite_setOfPred_isRoot hq
  have hcont : Continuous fun τ : ℂ => finrankLinearMapComplexDef_2 a + τ • (finrankLinearMapComplexDef_2 b - finrankLinearMapComplexDef_2 a) := by fun_prop
  have h1 : ∀ᶠ τ in nhdsWithin (0 : ℂ) {0}ᶜ, finrankLinearMapComplexDef_2 a + τ • (finrankLinearMapComplexDef_2 b - finrankLinearMapComplexDef_2 a) ∈ N := by
    apply eventually_nhdsWithin_of_eventually_nhds
    apply hcont.continuousAt.preimage_mem_nhds
    simpa using hN
  have h2 : ∀ᶠ τ in nhdsWithin (0 : ℂ) {0}ᶜ, τ ∉ {x | q.IsRoot x} \ {0} := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (hfin.subset Set.diff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  have h3 : ∀ᶠ τ in nhdsWithin (0 : ℂ) {0}ᶜ, τ ≠ 0 := self_mem_nhdsWithin
  obtain ⟨τ, h_step_42157, h_step_39992, h_step_31128⟩ := (h1.and (h2.and h3)).exists
  refine ⟨τ, ?_, ?_⟩
  · rw [complex_coeff_iff_lem, ← h_step_12378]
    intro h; exact h_step_39992 ⟨h, h_step_31128⟩
  · have : finrankLinearMapComplexDef_2 (τ • (b - a) + a) = finrankLinearMapComplexDef_2 a + τ • (finrankLinearMapComplexDef_2 b - finrankLinearMapComplexDef_2 a) := by
      rw [map_add, map_smul, map_sub, add_comm]
    rw [this]; exact h_step_42157

theorem mem_of_complex_lem_53 [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra] (u : 𝔤)
    (hu : LieAlgebra.IsRegular ℂ u) : u ∈ linearMapComplexDef_19 H := by
  have hrefl : linearMapComplexListDef_3 (LieEquiv.refl : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) := ⟨[], fun e he => by simp at he, fun x => rfl⟩
  have hinj := (finrankLinearMapComplexDef_2 (𝔤 := 𝔤)).injective
  have hA1 : ∀ v, v ∈ linearMapComplexDef_19 H → LieAlgebra.IsRegular ℂ v →
      ∀ᶠ p' in nhds (finrankLinearMapComplexDef_2 v), ∀ v', finrankLinearMapComplexDef_2 v' = p' → v' ∈ linearMapComplexDef_19 H := by
    intro v aux_sym_6589 hr
    refine Filter.mem_of_superset (nhds_mem_of_complex_lem_5 H v aux_sym_6589 (complex_lem_109 v hr)) ?_
    rintro _ ⟨v'', hv'', rfl⟩ v' hv'
    rw [hinj hv']; exact hv''
  have hA2 : ∀ v, v ∉ linearMapComplexDef_19 H → LieAlgebra.IsRegular ℂ v →
      ∀ᶠ p' in nhds (finrankLinearMapComplexDef_2 v), ∀ v', finrankLinearMapComplexDef_2 v' = p' → LieAlgebra.IsRegular ℂ v' → v' ∉ linearMapComplexDef_19 H := by
    intro v aux_sym_6589 hr
    haveI hL := complex_lem_109 v hr
    refine Filter.mem_of_superset (nhds_mem_of_complex_lem_5 (LieSubalgebra.engel ℂ v) v
      ⟨LieEquiv.refl, hrefl, LieSubalgebra.self_mem_engel ℂ v⟩ hL) ?_
    rintro _ ⟨v'', ⟨σ, hσ, h_step_19508⟩, rfl⟩ v' hv' hr' ⟨ψ, hψ, h_step_30256⟩
    have he : v' = v'' := hinj hv'
    subst he
    have hc' := complex_lem_109 v' hr'
    have h1 : σ.symm v ∈ LieSubalgebra.engel ℂ v' :=
      (complex_iff_of_linear_map_lem (LieSubalgebra.engel ℂ v) σ v' h_step_19508 hc' _).mpr
        (by rw [LieEquiv.apply_symm_apply]; exact LieSubalgebra.self_mem_engel ℂ v)
    have h2 : ψ (σ.symm v) ∈ H := (complex_iff_of_linear_map_lem H ψ v' h_step_30256 hc' _).mp h1
    exact aux_sym_6589 ⟨σ.symm.trans ψ, of_linear_map_complex_lem_17 (of_linear_map_complex_lem_7 hσ) hψ, h2⟩
  obtain ⟨h0, aux_sym_8602, hreg⟩ := aux_lem_15376 𝔤 H
  have hc0 : (LieSubalgebra.engel ℂ h0).IsCartanSubalgebra := by rw [hreg]; infer_instance
  obtain ⟨h_step_23458, hr1, hm1⟩ := complex_mem_of_finrank_nhds_lem h0 u hu _ (nhds_mem_of_complex_lem_5 H h0 ⟨LieEquiv.refl, hrefl, aux_sym_8602⟩ hc0)
  set h1 := h_step_23458 • (u - h0) + h0
  have h_step_23650 : h1 ∈ linearMapComplexDef_19 H := by obtain ⟨v, aux_sym_6589, h_step_3236⟩ := hm1; rw [← hinj h_step_3236]; exact aux_sym_6589
  by_contra hnot
  obtain ⟨q, h_step_12378⟩ := poly_complex_eq_lem_16 h1 (u - h1) (LieAlgebra.rank ℂ 𝔤)
  have aux_sym_1386 : q.eval 1 ≠ 0 := by
    rw [h_step_12378, one_smul, sub_add_cancel]; exact (complex_coeff_iff_lem u).mp hu
  have hq : q ≠ 0 := by intro h; rw [h] at aux_sym_1386; simp at aux_sym_1386
  have h_step_15085 : ∀ τ, ¬ q.IsRoot τ → LieAlgebra.IsRegular ℂ (τ • (u - h1) + h1) := fun τ h => by
    rw [complex_coeff_iff_lem, ← h_step_12378]; exact h
  have hℓ : ∀ τ : ℂ, finrankLinearMapComplexDef_2 (τ • (u - h1) + h1) = finrankLinearMapComplexDef_2 h1 + τ • (finrankLinearMapComplexDef_2 u - finrankLinearMapComplexDef_2 h1) :=
    fun τ => by rw [map_add, map_smul, map_sub, add_comm]
  have hcont : Continuous fun τ : ℂ => finrankLinearMapComplexDef_2 (τ • (u - h1) + h1) := by
    simp_rw [hℓ]; fun_prop
  have hT : IsPreconnected ({τ | q.IsRoot τ}ᶜ : Set ℂ) :=
    (Set.Countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (Polynomial.finite_setOfPred_isRoot hq).countable
      ).isConnected.isPreconnected
  let A1 : Set (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
    {p | ∀ᶠ p' in nhds p, ∀ v', finrankLinearMapComplexDef_2 v' = p' → v' ∈ linearMapComplexDef_19 H}
  let A2 : Set (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
    {p | ∀ᶠ p' in nhds p, ∀ v', finrankLinearMapComplexDef_2 v' = p' → LieAlgebra.IsRegular ℂ v' → v' ∉ linearMapComplexDef_19 H}
  have h_step_33471 : IsOpen ((fun τ : ℂ => finrankLinearMapComplexDef_2 (τ • (u - h1) + h1)) ⁻¹' A1) :=
    isOpen_setOf_eventually_nhds.preimage hcont
  have h_step_4870 : IsOpen ((fun τ : ℂ => finrankLinearMapComplexDef_2 (τ • (u - h1) + h1)) ⁻¹' A2) :=
    isOpen_setOf_eventually_nhds.preimage hcont
  have hcover : {τ | q.IsRoot τ}ᶜ ⊆ (fun τ : ℂ => finrankLinearMapComplexDef_2 (τ • (u - h1) + h1)) ⁻¹' A1 ∪
      (fun τ : ℂ => finrankLinearMapComplexDef_2 (τ • (u - h1) + h1)) ⁻¹' A2 := by
    intro τ hτ
    by_cases aux_sym_6589 : τ • (u - h1) + h1 ∈ linearMapComplexDef_19 H
    · exact Or.inl (hA1 _ aux_sym_6589 (h_step_15085 τ hτ))
    · exact Or.inr (hA2 _ aux_sym_6589 (h_step_15085 τ hτ))
  have hne1 : ({τ | q.IsRoot τ}ᶜ ∩ (fun τ : ℂ => finrankLinearMapComplexDef_2 (τ • (u - h1) + h1)) ⁻¹' A1).Nonempty := by
    have h_step_23048 : ¬ q.IsRoot 0 := by
      intro h
      rw [Polynomial.IsRoot, h_step_12378, zero_smul, zero_add] at h
      exact ((complex_coeff_iff_lem h1).mp hr1) h
    refine ⟨0, h_step_23048, ?_⟩
    show (finrankLinearMapComplexDef_2 ((0 : ℂ) • (u - h1) + h1)) ∈ A1
    rw [zero_smul, zero_add]
    exact hA1 _ h_step_23650 hr1
  have hne2 : ({τ | q.IsRoot τ}ᶜ ∩ (fun τ : ℂ => finrankLinearMapComplexDef_2 (τ • (u - h1) + h1)) ⁻¹' A2).Nonempty := by
    refine ⟨1, fun h => aux_sym_1386 h, ?_⟩
    show (finrankLinearMapComplexDef_2 ((1 : ℂ) • (u - h1) + h1)) ∈ A2
    rw [one_smul, sub_add_cancel]
    exact hA2 _ hnot hu
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := hT _ _ h_step_33471 h_step_4870 hcover hne1 hne2
  have hr := h_step_15085 τ hτ
  exact (hτ2.self_of_nhds _ rfl hr) (hτ1.self_of_nhds _ rfl)

end Line

theorem aux_lem_9342 : complexListProdDef := by
  intro 𝔤 _ _ _ _ H _ y hK
  have hrefl : linearMapComplexListDef_3 (LieEquiv.refl : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) := ⟨[], fun e he => by simp at he, fun x => rfl⟩
  haveI := hK
  have hN := nhds_mem_of_complex_lem_5 (LieSubalgebra.engel ℂ y) y ⟨LieEquiv.refl, hrefl, LieSubalgebra.self_mem_engel ℂ y⟩ hK
  obtain ⟨b, hb⟩ := LieAlgebra.exists_isRegular ℂ 𝔤
  obtain ⟨τ, hr, hm⟩ := complex_mem_of_finrank_nhds_lem y b hb _ hN
  obtain ⟨v, ⟨σ, hσ, h_step_19508⟩, h_step_3236⟩ := hm
  have aux_sym_6589 : v = τ • (b - y) + y := finrankLinearMapComplexDef_2.injective h_step_3236
  subst aux_sym_6589
  obtain ⟨ψ, hψ, h_step_30256⟩ := mem_of_complex_lem_53 H _ hr
  have hc' := complex_lem_109 _ hr
  have h1 : σ.symm y ∈ LieSubalgebra.engel ℂ (τ • (b - y) + y) :=
    (complex_iff_of_linear_map_lem (LieSubalgebra.engel ℂ y) σ _ h_step_19508 hc' _).mpr
      (by rw [LieEquiv.apply_symm_apply]; exact LieSubalgebra.self_mem_engel ℂ y)
  have h2 : ψ (σ.symm y) ∈ H := (complex_iff_of_linear_map_lem H ψ _ h_step_30256 hc' _).mp h1
  obtain ⟨w, hw, h_step_52580⟩ := of_linear_map_complex_lem_17 (of_linear_map_complex_lem_7 hσ) hψ
  refine ⟨w, hw, ?_⟩
  rw [← prod_eq_of_complex_list_lem w hw, ← h_step_52580]
  exact h2

theorem aux_lem_13809 : complexDef_83 := aux_lem_28629 aux_lem_9342

end aux_sym_6671.aux_sym_3199
