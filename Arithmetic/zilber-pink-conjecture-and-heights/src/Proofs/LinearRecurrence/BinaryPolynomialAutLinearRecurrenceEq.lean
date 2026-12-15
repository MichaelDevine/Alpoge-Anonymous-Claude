import Mathlib
import Proofs.MatrixLinear.BinaryPolynomialMatrixLinearStruct116
set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomial
open LieAlgebra LieSubalgebra

theorem linear_recurrence_eq_zero_lem_40 {V : Type*} [AddCommGroup V] [Module ℂ V] (f : Module.End ℂ V)
    (hf : f.IsSemisimple) (n : ℕ) (y : V) (hy : (f ^ n) y = 0) : f y = 0 := by
  have hp' : ∀ v ∈ LinearMap.ker (f ^ n), f v ∈ LinearMap.ker (f ^ n) := by
    intro v core_arithmetic_eq_lem_15176
    simp only [LinearMap.mem_ker] at core_arithmetic_eq_lem_15176 ⊢
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, core_arithmetic_eq_lem_15176, map_zero]
  have hp : LinearMap.ker (f ^ n) ∈ f.invtSubmodule := by
    rw [Module.End.mem_invtSubmodule]; exact fun v core_arithmetic_eq_lem_15176 => hp' v core_arithmetic_eq_lem_15176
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

theorem linear_recurrence_mem_lem_112 {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
    (x : 𝔤) (hx : (LieAlgebra.ad ℂ 𝔤 x).IsSemisimple) :
    ∃ K : LieSubalgebra ℂ 𝔤, K.IsCartanSubalgebra ∧ x ∈ K := by
  have hC : ∀ y ∈ engel ℂ x, ⁅x, y⁆ = 0 := fun y hy => by
    obtain ⟨n, hn⟩ := (mem_engel_iff ℂ x y).mp hy
    simpa using linear_recurrence_eq_zero_lem_40 _ hx n y hn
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
    have prop_fld_2238 : n ∈ engel ℂ x := by
      rw [mem_engel_iff]
      refine ⟨2, ?_⟩
      have h2 : ⁅x, ⁅n, x⁆⁆ = 0 := by rw [← hz]; exact hC z z.2
      rw [pow_two, Module.End.mul_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply, ← lie_skew x n, lie_neg, h2, neg_zero]
    have hnN : (⟨n, prop_fld_2238⟩ : engel ℂ x) ∈ (engel ℂ c).normalizer := by
      rw [mem_normalizer_iff]
      intro y hy
      have h3 := hn y (by rw [mem_map]; exact ⟨y, hy, rfl⟩)
      rw [mem_map] at h3
      obtain ⟨w, hw, hw'⟩ := h3
      have : w = ⁅(⟨n, prop_fld_2238⟩ : engel ℂ x), y⁆ := Subtype.ext hw'
      rw [← this]; exact hw
    rw [hc.self_normalizing] at hnN
    rw [mem_map]
    exact ⟨_, hnN, rfl⟩


section Aut
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

def finrankSumDef (e : 𝔤) : Module.End ℂ 𝔤 :=
  ∑ j ∈ Finset.range (Module.finrank ℂ 𝔤), (j.factorial : ℂ)⁻¹ • LieAlgebra.ad ℂ 𝔤 e ^ j

theorem finrank_eq_zero_lem_2 (f : Module.End ℂ 𝔤) (hf : IsNilpotent f) :
    f ^ Module.finrank ℂ 𝔤 = 0 := by
  obtain ⟨m, hm⟩ := hf
  have h := Module.End.ker_pow_le_ker_pow_finrank f m
  rw [hm, LinearMap.ker_zero, top_le_iff, LinearMap.ker_eq_top] at h
  exact h

local instance h_step_hyp_45286 : Module ℚ 𝔤 := Module.compHom 𝔤 (algebraMap ℚ ℂ)

def linearRecurrenceDef_6 (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤 :=
  LieDerivation.exp (LieDerivation.ad ℂ 𝔤 e)
    (by rw [LieDerivation.coe_ad_apply_eq_ad_apply]; exact he)

theorem linear_recurrence_eq_lem_210 (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (y : 𝔤) :
    linearRecurrenceDef_6 e he y = finrankSumDef e y := by
  unfold linearRecurrenceDef_6
  rw [LieDerivation.exp_map_apply, LieDerivation.coe_ad_apply_eq_ad_apply,
    IsNilpotent.exp_eq_sum (finrank_eq_zero_lem_2 _ he), finrankSumDef, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply]
  show (algebraMap ℚ ℂ ((j.factorial : ℚ)⁻¹)) • ((LieAlgebra.ad ℂ 𝔤 e ^ j) y) =
    ((j.factorial : ℂ)⁻¹) • ((LieAlgebra.ad ℂ 𝔤 e ^ j) y)
  simp

def absDef_330 : (w : List 𝔤) → (∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) → 𝔤 ≃ₗ⁅ℂ⁆ 𝔤
  | [], _ => LieEquiv.refl
  | e :: w, h => (absDef_330 w fun a ha => h a (List.mem_cons_of_mem e ha)).trans
      (linearRecurrenceDef_6 e (h e List.mem_cons_self))

theorem linear_recurrence_eq_lem_272 (w : List 𝔤) (h : ∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (y : 𝔤) :
    absDef_330 w h y = (w.map finrankSumDef).prod y := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    simp only [absDef_330, LieEquiv.trans_apply, List.map_cons, List.prod_cons, Module.End.mul_apply]
    rw [linear_recurrence_eq_lem_210, ih]

omit [FiniteDimensional ℂ 𝔤] in
theorem linear_recurrence_mem_lem_56 (σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) (y z : 𝔤) (hz : z ∈ LieSubalgebra.engel ℂ y) :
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

theorem linear_recurrence_eq_lem_680 (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e))
    (coeff_ne_zero_of_val_lem : IsNilpotent (LieAlgebra.ad ℂ 𝔤 (-e))) (x : 𝔤) :
    (linearRecurrenceDef_6 e he).symm x = linearRecurrenceDef_6 (-e) coeff_ne_zero_of_val_lem x := by
  show IsNilpotent.exp (-(LieDerivation.ad ℂ 𝔤 e).toLinearMap) x =
    IsNilpotent.exp (LieDerivation.ad ℂ 𝔤 (-e)).toLinearMap x
  rw [map_neg]; rfl

end Aut

def LinearRecurrenceStruct14 : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra] (y : 𝔤),
  (LieSubalgebra.engel ℂ y).IsCartanSubalgebra →
  ∃ w : List 𝔤, (∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) ∧ (w.map finrankSumDef).prod y ∈ H

def LinearRecurrenceStruct10 : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [LieAlgebra.IsKilling ℂ 𝔤] (K : LieSubalgebra ℂ 𝔤) [K.IsCartanSubalgebra],
  ∃ y ∈ K, LieSubalgebra.engel ℂ y = K

theorem linear_recurrence_eq_zero_lem_86 {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
    [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra] :
    ∀ a ∈ H, ∀ b ∈ H, ⁅a, b⁆ = 0 := fun a ha b hb =>
  congrArg Subtype.val (trivial_lie_zero H H ⟨a, ha⟩ ⟨b, hb⟩)

theorem linear_recurrence_eq_lem_440 (hc : LinearRecurrenceStruct14) (hg : LinearRecurrenceStruct10) : IsArtinGaloisExistsPred68 := by
  intro 𝔤 _ _ _ _ H _ x hx
  obtain ⟨K, hK, hxK⟩ := linear_recurrence_mem_lem_112 x hx
  haveI := hK
  obtain ⟨y, h_step_hyp_17542, h_step_hyp_43492⟩ := hg 𝔤 K
  obtain ⟨w, hw, hwy⟩ := hc 𝔤 H y (h_step_hyp_43492 ▸ hK)
  set σ := absDef_330 w hw
  have h_step_hyp_11542 : σ y ∈ H := by rw [linear_recurrence_eq_lem_272]; exact hwy
  have hHK : ∀ h ∈ H, σ.symm h ∈ K := by
    intro h hh
    have h1 : h ∈ LieSubalgebra.engel ℂ (σ y) := by
      rw [LieSubalgebra.mem_engel_iff]
      exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact linear_recurrence_eq_zero_lem_86 H _ h_step_hyp_11542 _ hh⟩
    have h2 := linear_recurrence_mem_lem_56 σ.symm (σ y) h h1
    rw [LieEquiv.symm_apply_apply, h_step_hyp_43492] at h2
    exact h2
  have h_step_hyp_35992 : ∀ k ∈ K, σ k ∈ H := by
    intro k hk
    rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := H), LieSubalgebra.mem_normalizer_iff]
    intro h hh
    have h3 : ⁅k, σ.symm h⁆ = 0 := linear_recurrence_eq_zero_lem_86 K _ hk _ (hHK h hh)
    have h4 : ⁅σ k, h⁆ = σ ⁅k, σ.symm h⁆ := by rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply]
    rw [h4, h3, map_zero]
    exact H.zero_mem
  refine ⟨w, hw, ?_⟩
  change (w.map finrankSumDef).prod x ∈ H
  rw [← linear_recurrence_eq_lem_272 w hw]
  exact h_step_hyp_35992 x hxK

theorem linear_recurrence_exists_lem_58 : LinearRecurrenceStruct10 := by
  intro 𝔤 _ _ _ _ K _
  classical
  have hex : ∃ sumDef_200 : K, ∀ χ : {χ : LieModule.Weight ℂ K 𝔤 // χ.IsNonZero}, (χ.1 : K → ℂ) sumDef_200 ≠ 0 := by
    obtain ⟨sumDef_200, hy0⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
      (fun χ : {χ : LieModule.Weight ℂ K 𝔤 // χ.IsNonZero} => (χ.1.toLinear : Module.Dual ℂ K))
      (fun χ => by
        by_contra hc
        push Not at hc
        exact χ.2 (by ext x; exact hc x))
    exact ⟨sumDef_200, fun χ => hy0 χ⟩
  obtain ⟨sumDef_200, hy0⟩ := hex
  refine ⟨(sumDef_200 : 𝔤), sumDef_200.2, ?_⟩
  apply le_antisymm
  · intro z hz
    obtain ⟨n, hn⟩ := (LieSubalgebra.mem_engel_iff ℂ (sumDef_200 : 𝔤) z).mp hz
    have hT : LieModule.toEnd ℂ K 𝔤 sumDef_200 = LieAlgebra.ad ℂ 𝔤 (sumDef_200 : 𝔤) := by
      ext v; simp
    have h_step_hyp_21172 : z ∈ LieModule.genWeightSpaceOf 𝔤 (0 : ℂ) sumDef_200 := by
      rw [LieModule.mem_genWeightSpaceOf]
      exact ⟨n, by simpa [hT] using hn⟩
    have htop : z ∈ ⨆ χ : K → ℂ, LieModule.genWeightSpace 𝔤 χ := by
      rw [LieModule.iSup_genWeightSpace_eq_top]; exact LieSubmodule.mem_top z
    rw [iSup_split_single _ (0 : K → ℂ)] at htop
    have hB : (⨆ (χ : K → ℂ) (_ : χ ≠ 0), LieModule.genWeightSpace 𝔤 χ) ≤
        ⨆ (μ : ℂ) (_ : μ ≠ 0), LieModule.genWeightSpaceOf 𝔤 μ sumDef_200 := by
      refine iSup₂_le fun χ hχ => ?_
      by_cases hb : LieModule.genWeightSpace 𝔤 χ = ⊥
      · rw [hb]; exact bot_le
      · have coeff_ne_zero_of_val_lem : χ sumDef_200 ≠ 0 := hy0 ⟨⟨χ, hb⟩, fun h => hχ h⟩
        exact (LieModule.genWeightSpace_le_genWeightSpaceOf 𝔤 sumDef_200 χ).trans
          (le_iSup₂_of_le (χ sumDef_200) coeff_ne_zero_of_val_lem le_rfl)
    obtain ⟨a, ha, b, hb, hab⟩ := (LieSubmodule.mem_sup _ _ z).mp htop
    have ha0 : a ∈ LieModule.genWeightSpaceOf 𝔤 (0 : ℂ) sumDef_200 := by
      have := LieModule.genWeightSpace_le_genWeightSpaceOf 𝔤 sumDef_200 (0 : K → ℂ) ha
      simpa using this
    have polynomial_rings_eq_lem_496 : b ∈ LieModule.genWeightSpaceOf 𝔤 (0 : ℂ) sumDef_200 := by
      have : b = z - a := by rw [← hab]; abel
      rw [this]; exact sub_mem h_step_hyp_21172 ha0
    have hdis := (LieModule.iSupIndep_genWeightSpaceOf ℂ K 𝔤 sumDef_200) (0 : ℂ)
    have hb' : b = 0 := by
      have := hdis.le_bot ((LieSubmodule.mem_inf _ _ b).mpr ⟨polynomial_rings_eq_lem_496, hB hb⟩)
      simpa using this
    have hza : z = a := by rw [← hab, hb', add_zero]
    rw [hza]
    have h0 := LieAlgebra.rootSpace_zero_eq ℂ 𝔤 K
    have : a ∈ LieAlgebra.rootSpace K (0 : K → ℂ) := ha
    rw [h0] at this
    exact this
  · intro h hh
    rw [LieSubalgebra.mem_engel_iff]
    exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact linear_recurrence_eq_zero_lem_86 K _ sumDef_200.2 _ hh⟩

theorem finrank_eq_lem_302 (hc : LinearRecurrenceStruct14) : IsArtinGaloisExistsPred68 := linear_recurrence_eq_lem_440 hc linear_recurrence_exists_lem_58

section Analytic
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

def finrankDef_6 : 𝔤 ≃ₗ[ℂ] (Fin (Module.finrank ℂ 𝔤) → ℂ) := (Module.finBasis ℂ 𝔤).equivFun

def finrankDef_2 (A : Module.End ℂ 𝔤) :
    (Fin (Module.finrank ℂ 𝔤) → ℂ) →L[ℂ] (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
  LinearMap.toContinuousLinearMap
    ((finrankDef_6.toLinearMap ∘ₗ A) ∘ₗ (finrankDef_6 (𝔤 := 𝔤)).symm.toLinearMap)

theorem linear_recurrence_eq_of_finrank_lem (A : Module.End ℂ 𝔤) (v : Fin (Module.finrank ℂ 𝔤) → ℂ) :
    finrankDef_2 A v = finrankDef_6 (A (finrankDef_6.symm v)) := rfl

theorem linear_recurrence_eq_lem_602 (A B : Module.End ℂ 𝔤) : finrankDef_2 (A * B) = finrankDef_2 A * finrankDef_2 B := by
  ext1 v; simp [linear_recurrence_eq_of_finrank_lem]

theorem linear_recurrence_eq_lem_230 : finrankDef_2 (1 : Module.End ℂ 𝔤) = 1 := by
  ext1 v; simp [linear_recurrence_eq_of_finrank_lem]

theorem abs_sum_mem_lem_12 (l : List (Module.End ℂ 𝔤)) : finrankDef_2 l.prod = (l.map finrankDef_2).prod := by
  induction l with
  | nil => simp [linear_recurrence_eq_lem_230]
  | cons a l ih => simp [linear_recurrence_eq_lem_602, ih]

theorem sum_mem_lem_160 (s : Finset ℕ) (c : ℕ → ℂ) (A : ℕ → Module.End ℂ 𝔤) :
    finrankDef_2 (∑ j ∈ s, c j • A j) = ∑ j ∈ s, c j • finrankDef_2 (A j) := by
  ext1 v; simp [linear_recurrence_eq_of_finrank_lem, map_sum, map_smul]

end Analytic

theorem sum_mem_lem_1236 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (N : ℕ) (hN : 2 ≤ N)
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

theorem linear_recurrence_eq_lem_996 {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {𝔸 : Type*} [NormedRing 𝔸]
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

section h_step_hyp_6140
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

theorem finrank_sum_mem_lem_2 (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (c : ℂ) :
    finrankSumDef (c • e) = ∑ j ∈ Finset.range (Module.finrank ℂ 𝔤 + 1 + 1),
      (c ^ j * (j.factorial : ℂ)⁻¹) • LieAlgebra.ad ℂ 𝔤 e ^ j := by
  unfold finrankSumDef
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have h0 := finrank_eq_zero_lem_2 _ he
  have h1 : LieAlgebra.ad ℂ 𝔤 e ^ (Module.finrank ℂ 𝔤 + 1) = 0 := by rw [pow_succ, h0, zero_mul]
  rw [h0, h1, smul_zero, smul_zero, add_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_pow, smul_smul, mul_comm]

omit [FiniteDimensional ℂ 𝔤] in
theorem linear_recurrence_prop_lem_118 (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (c : ℂ) :
    IsNilpotent (LieAlgebra.ad ℂ 𝔤 (c • e)) := by
  obtain ⟨k, hk⟩ := he
  exact ⟨k, by rw [map_smul, smul_pow, hk, smul_zero]⟩

theorem abs_exists_lem_326 (A : Module.End ℂ 𝔤) (z : 𝔤) : finrankDef_6 (A z) = finrankDef_2 A (finrankDef_6 z) := by
  rw [linear_recurrence_eq_of_finrank_lem, LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 1000000 in
theorem abs_exists_lem_328 [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra]
    (h0 : 𝔤) (infPlaceFinPlaceDiscrDef : h0 ∈ H) (hreg : LieSubalgebra.engel ℂ h0 = H) :
    finrankDef_6 '' {v : 𝔤 | ∃ w : List 𝔤, (∀ a ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 a)) ∧
      ∃ z ∈ H, v = (w.map finrankSumDef).prod z} ∈ nhds (finrankDef_6 h0) := by
  classical
  let ι := {χ : LieModule.Weight ℂ H 𝔤 // χ.IsNonZero}
  let _ : Fintype ι := Fintype.ofFinite ι
  have hex : ∀ i : ι, ∃ x ∈ LieAlgebra.rootSpace H (i.1 : H → ℂ), x ≠ 0 :=
    fun i => i.1.exists_ne_zero
  choose e h_step_hyp_12326 h_eq_hyp_9148 using hex
  have hχ : ∀ i : ι, (i.1 : H → ℂ) ≠ 0 := fun i h => i.2 h
  have hnil : ∀ i, IsNilpotent (LieAlgebra.ad ℂ 𝔤 (e i)) := fun i =>
    LieAlgebra.isNilpotent_ad_of_mem_rootSpace (H := H) (hχ i) (h_step_hyp_12326 i)
  have h_step_hyp_47926 : ∀ i : ι, ⁅e i, h0⁆ = -((i.1 : H → ℂ) ⟨h0, infPlaceFinPlaceDiscrDef⟩) • e i := fun i => by
    have h := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (h_step_hyp_12326 i) ⟨h0, infPlaceFinPlaceDiscrDef⟩
    change ⁅h0, e i⁆ = _ at h
    rw [← lie_skew, h, neg_smul]
  have zmodDef_48 : ∀ i : ι, (i.1 : H → ℂ) ⟨h0, infPlaceFinPlaceDiscrDef⟩ ≠ 0 := by
    intro i hi
    have h1 : e i ∈ LieSubalgebra.engel ℂ h0 := by
      rw [LieSubalgebra.mem_engel_iff]
      refine ⟨1, ?_⟩
      rw [pow_one, LieAlgebra.ad_apply, ← lie_skew, h_step_hyp_47926 i, hi, neg_zero, zero_smul, neg_zero]
    rw [hreg] at h1
    have h2 : e i ∈ LieAlgebra.rootSpace H (0 : H → ℂ) := by
      rw [LieAlgebra.rootSpace_zero_eq ℂ 𝔤 H]; exact h1
    have hd : Disjoint (LieModule.genWeightSpace 𝔤 (i.1 : H → ℂ))
        (LieModule.genWeightSpace 𝔤 (0 : H → ℂ)) :=
      (LieModule.iSupIndep_genWeightSpace ℂ H 𝔤).pairwiseDisjoint (hχ i)
    have := hd.le_bot ((LieSubmodule.mem_inf _ _ _).mpr ⟨h_step_hyp_12326 i, h2⟩)
    exact h_eq_hyp_9148 i (by simpa using this)
  let n := Module.finrank ℂ 𝔤
  let l := (Finset.univ : Finset ι).toList
  let b := Module.finBasis ℂ H
  let m := Module.finrank ℂ H
  obtain ⟨h_step_hyp_10720, h_step_hyp_50860⟩ : ∃ h_step_hyp_10720 : ι → ℂ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)), h_step_hyp_10720 = fun i c =>
      ∑ j ∈ Finset.range (n + 1 + 1), (c ^ j * (j.factorial : ℂ)⁻¹) •
        finrankDef_2 (LieAlgebra.ad ℂ 𝔤 (e i) ^ j) := ⟨_, rfl⟩
  have hfexp : ∀ i c, h_step_hyp_10720 i c = finrankDef_2 (finrankSumDef (c • e i)) := fun i c => by
    rw [h_step_hyp_50860, finrank_sum_mem_lem_2 (e i) (hnil i) c, sum_mem_lem_160]
  have h_step_hyp_25000 : ∀ i, h_step_hyp_10720 i 0 = 1 := fun i => by
    rw [h_step_hyp_50860]
    dsimp only
    rw [Finset.sum_eq_single 0]
    · simp [linear_recurrence_eq_lem_230]
    · intro j _ hj; simp [zero_pow hj]
    · intro h; simp at h
  let MatrixLinearNs380 : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ) := LinearMap.toContinuousLinearMap
    (finrankDef_6.toLinearMap ∘ₗ H.toSubmodule.subtype ∘ₗ b.equivFun.symm.toLinearMap)
  let F : (ι → ℂ) × (Fin m → ℂ) → (Fin n → ℂ) := fun p =>
    (l.map fun i => h_step_hyp_10720 i (p.1 i)).prod (finrankDef_6 (h0 + ((b.equivFun.symm p.2 : H) : 𝔤)))
  have h_step_hyp_6472 : ∀ p, F p ∈ finrankDef_6 '' {v : 𝔤 | ∃ w : List 𝔤, (∀ a ∈ w,
      IsNilpotent (LieAlgebra.ad ℂ 𝔤 a)) ∧ ∃ z ∈ H, v = (w.map finrankSumDef).prod z} := by
    intro p
    refine ⟨((l.map fun i => p.1 i • e i).map finrankSumDef).prod (h0 + ((b.equivFun.symm p.2 : H) : 𝔤)),
      ⟨l.map fun i => p.1 i • e i, ?_, _, H.add_mem infPlaceFinPlaceDiscrDef (b.equivFun.symm p.2).2, rfl⟩, ?_⟩
    · intro a ha
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      exact linear_recurrence_prop_lem_118 _ (hnil i) _
    · rw [abs_exists_lem_326, abs_sum_mem_lem_12, List.map_map, List.map_map]
      simp only [F, hfexp, Function.comp_def]
  obtain ⟨f', hf'⟩ : ∃ f' : ι → ((ι → ℂ) × (Fin m → ℂ)) →L[ℂ] ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)),
      f' = fun i =>
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (finrankDef_2 (LieAlgebra.ad ℂ 𝔤 (e i) ^ 1))).comp
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))) :=
    ⟨_, rfl⟩
  have core_arithmetic_eq_lem_3242 : ∀ i, HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) => h_step_hyp_10720 i (p.1 i)) (f' i) 0 := by
    intro i
    have hg := sum_mem_lem_1236 (W := (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (n + 1 + 1) (by omega)
      (fun j => finrankDef_2 (LieAlgebra.ad ℂ 𝔤 (e i) ^ j))
    have hf : HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) => p.1 i)
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))) 0 :=
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))).hasStrictFDerivAt
    rw [h_step_hyp_50860, hf']
    exact HasStrictFDerivAt.comp (0 : (ι → ℂ) × (Fin m → ℂ)) (hasStrictDerivAt_iff_hasStrictFDerivAt.mp hg) hf
  have mvpoly_poly_tot_deg_le_lem_206 : HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) => (l.map fun i => h_step_hyp_10720 i (p.1 i)).prod)
      (l.map f').sum 0 :=
    linear_recurrence_eq_lem_996 l (fun i p => h_step_hyp_10720 i (p.1 i)) f' (0 : (ι → ℂ) × (Fin m → ℂ)) (fun i => h_step_hyp_25000 i) core_arithmetic_eq_lem_3242
  have hu : HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) =>
      finrankDef_6 (h0 + ((b.equivFun.symm p.2 : H) : 𝔤)))
      (MatrixLinearNs380.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))) 0 := by
    have : (fun p : (ι → ℂ) × (Fin m → ℂ) => finrankDef_6 (h0 + ((b.equivFun.symm p.2 : H) : 𝔤))) =
        fun p => finrankDef_6 h0 + (MatrixLinearNs380.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))) p := by
      funext p; rw [map_add]; rfl
    rw [this]
    exact ((MatrixLinearNs380.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))).hasStrictFDerivAt).const_add _
  have hF := mvpoly_poly_tot_deg_le_lem_206.clm_apply hu
  have hc0 : ∀ i, h_step_hyp_10720 i ((0 : (ι → ℂ) × (Fin m → ℂ)).1 i) = 1 := fun i => h_step_hyp_25000 i
  let G' : ((ι → ℂ) × (Fin m → ℂ)) →L[ℂ] (Fin n → ℂ) :=
    MatrixLinearNs380.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ)) +
      (∑ k, (ContinuousLinearMap.proj k).smulRight (finrankDef_6 ⁅e k, h0⁆)).comp
        (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))
  have h_step_hyp_32864 : ∀ t s, G' (t, s) = MatrixLinearNs380 s + ∑ k, t k • finrankDef_6 ⁅e k, h0⁆ := fun t s => by
    simp [G']
  have heq : ((fun p : (ι → ℂ) × (Fin m → ℂ) => (l.map fun i => h_step_hyp_10720 i (p.1 i)).prod) 0).comp
      (MatrixLinearNs380.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))) +
      ((l.map f').sum).flip (finrankDef_6 (h0 + ((b.equivFun.symm (0 : (ι → ℂ) × (Fin m → ℂ)).2 : H) : 𝔤)))
      = G' := by
    refine ContinuousLinearMap.ext fun p => ?_
    obtain ⟨t, s⟩ := p
    rw [h_step_hyp_32864]
    simp only [hc0, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, l, Finset.sum_map_toList, hf']
    simp
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [linear_recurrence_eq_of_finrank_lem, LinearEquiv.symm_apply_apply, LieAlgebra.ad_apply]
  have val_fld_2760 := hF.congr_fderiv heq
  have hH : ∀ z ∈ H, finrankDef_6 z ∈ LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ)) := fun z hz =>
    ⟨(0, b.equivFun ⟨z, hz⟩), by
      change G' (0, b.equivFun ⟨z, hz⟩) = finrankDef_6 z
      rw [h_step_hyp_32864]; simp [MatrixLinearNs380]⟩
  have hE : ∀ i, finrankDef_6 (e i) ∈ LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ)) := fun i => by
    refine ⟨(Pi.single i (-((i.1 : H → ℂ) ⟨h0, infPlaceFinPlaceDiscrDef⟩))⁻¹, 0), ?_⟩
    change G' (Pi.single i (-((i.1 : H → ℂ) ⟨h0, infPlaceFinPlaceDiscrDef⟩))⁻¹, 0) = finrankDef_6 (e i)
    rw [h_step_hyp_32864]
    simp only [map_zero, zero_add]
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, h_step_hyp_47926 i, map_smul, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr (zmodDef_48 i)),
        one_smul]
    · intro k _ hk; rw [Pi.single_eq_of_ne hk, zero_smul]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hsurj : LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨g, rfl⟩ := finrankDef_6.surjective v
    let PolynomialRingsNs1770 : Submodule ℂ 𝔤 := (LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ))).comap (finrankDef_6 : 𝔤 ≃ₗ[ℂ] _).toLinearMap
    suffices g ∈ PolynomialRingsNs1770 from this
    have hle : ∀ χ : LieModule.Weight ℂ H 𝔤, (LieModule.genWeightSpace 𝔤 χ : Submodule ℂ 𝔤) ≤ PolynomialRingsNs1770 := by
      intro χ x hx
      by_cases hz : χ.IsZero
      · have h_deriv_hyp_28 : (χ : H → ℂ) = 0 := hz
        have hx' : x ∈ LieAlgebra.rootSpace H (0 : H → ℂ) := by rw [← h_deriv_hyp_28]; exact hx
        rw [LieAlgebra.rootSpace_zero_eq ℂ 𝔤 H] at hx'
        exact hH x hx'
      · let i : ι := ⟨χ, hz⟩
        have hfr := LieAlgebra.IsKilling.finrank_rootSpace_eq_one χ hz
        obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨e i, h_step_hyp_12326 i⟩ : LieAlgebra.rootSpace H χ)
          (fun h => h_eq_hyp_9148 i (congrArg Subtype.val h))).mp hfr ⟨x, hx⟩
        have hxc : x = c • e i := (congrArg Subtype.val hc).symm
        show finrankDef_6 x ∈ LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ))
        rw [hxc, map_smul]
        exact Submodule.smul_mem _ c (hE i)
    have htop : (⨆ χ : LieModule.Weight ℂ H 𝔤, (LieModule.genWeightSpace 𝔤 χ : Submodule ℂ 𝔤)) = ⊤ :=
      LieSubmodule.iSup_toSubmodule_eq_top.mpr (LieModule.iSup_genWeightSpace_eq_top' ℂ H 𝔤)
    have : (⊤ : Submodule ℂ 𝔤) ≤ PolynomialRingsNs1770 := htop ▸ iSup_le hle
    exact this Submodule.mem_top
  have mvpoly_poly_coeff_eq_lem_106 := val_fld_2760.map_nhds_eq_of_surj hsurj
  have hmem := Filter.image_mem_map (m := fun p : (ι → ℂ) × (Fin m → ℂ) =>
    (l.map fun i => h_step_hyp_10720 i (p.1 i)).prod (finrankDef_6 (h0 + ((b.equivFun.symm p.2 : H) : 𝔤))))
    (Filter.univ_mem (f := nhds (0 : (ι → ℂ) × (Fin m → ℂ))))
  rw [mvpoly_poly_coeff_eq_lem_106] at hmem
  have h_mem_hyp_3636 : (l.map fun i => h_step_hyp_10720 i ((0 : (ι → ℂ) × (Fin m → ℂ)).1 i)).prod
      (finrankDef_6 (h0 + ((b.equivFun.symm (0 : (ι → ℂ) × (Fin m → ℂ)).2 : H) : 𝔤))) = finrankDef_6 h0 := by
    simp [h_step_hyp_25000]
  rw [h_mem_hyp_3636] at hmem
  refine Filter.mem_of_superset hmem ?_
  rintro _ ⟨p, -, rfl⟩
  exact h_step_hyp_6472 p
end h_step_hyp_6140

section Core
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

theorem linear_recurrence_eq_lem_582 (w₁ w₂ : List 𝔤) (h : ∀ e ∈ w₁ ++ w₂, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e))
    (x : 𝔤) : absDef_330 (w₁ ++ w₂) h x = absDef_330 w₁ (fun e he => h e (List.mem_append_left _ he))
      (absDef_330 w₂ (fun e he => h e (List.mem_append_right _ he)) x) := by
  rw [linear_recurrence_eq_lem_272, linear_recurrence_eq_lem_272, linear_recurrence_eq_lem_272, List.map_append, List.prod_append,
    Module.End.mul_apply]

def IsLinearRecurrenceExistsPred50 (σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) : Prop :=
  ∃ (w : List 𝔤) (h : ∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)), ∀ x, σ x = absDef_330 w h x

theorem linear_recurrence_eq_lem_26 {σ τ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤} (hσ : IsLinearRecurrenceExistsPred50 σ) (h : ∀ x, τ x = σ x) : IsLinearRecurrenceExistsPred50 τ := by
  obtain ⟨w, hw, e⟩ := hσ
  exact ⟨w, hw, fun x => (h x).trans (e x)⟩

theorem linear_recurrence_eq_lem_744 {σ τ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤} (hσ : IsLinearRecurrenceExistsPred50 σ) (hτ : IsLinearRecurrenceExistsPred50 τ) : IsLinearRecurrenceExistsPred50 (σ.trans τ) := by
  obtain ⟨w₁, h₁, e₁⟩ := hσ
  obtain ⟨w₂, h₂, e₂⟩ := hτ
  refine ⟨w₂ ++ w₁, fun e he => (List.mem_append.mp he).elim (h₂ e) (h₁ e), fun x => ?_⟩
  rw [linear_recurrence_eq_lem_582, LieEquiv.trans_apply, e₁, e₂]

theorem linear_recurrence_prop_lem_178 (w : List 𝔤) (h : ∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) :
    IsLinearRecurrenceExistsPred50 (absDef_330 w h).symm := by
  induction w with
  | nil => exact ⟨[], fun e he => by simp at he, fun x => rfl⟩
  | cons e w ih =>
    have he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e) := h e List.mem_cons_self
    have coeff_ne_zero_of_val_lem : IsNilpotent (LieAlgebra.ad ℂ 𝔤 (-e)) := by
      obtain ⟨k, hk⟩ := he; exact ⟨k, by rw [map_neg, neg_pow, hk, mul_zero]⟩
    have h1 : IsLinearRecurrenceExistsPred50 (linearRecurrenceDef_6 e he).symm :=
      ⟨[-e], fun a ha => by rw [List.mem_singleton.mp ha]; exact coeff_ne_zero_of_val_lem, fun x => by
        rw [linear_recurrence_eq_lem_680 e he coeff_ne_zero_of_val_lem]; rfl⟩
    exact linear_recurrence_eq_lem_26 (linear_recurrence_eq_lem_744 h1 (ih _)) fun x => rfl

theorem linear_recurrence_eq_lem_216 {σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤} (hσ : IsLinearRecurrenceExistsPred50 σ) : IsLinearRecurrenceExistsPred50 σ.symm := by
  obtain ⟨w, h, e⟩ := hσ
  have : σ = absDef_330 w h := LieEquiv.ext e
  subst this
  exact linear_recurrence_prop_lem_178 w h

def IsAbsIffPred18 (L : LieSubalgebra ℂ 𝔤) : Set 𝔤 := {v | ∃ σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤, IsLinearRecurrenceExistsPred50 σ ∧ σ v ∈ L}

theorem linear_recurrence_iff_lem_34 [LieAlgebra.IsKilling ℂ 𝔤] (L : LieSubalgebra ℂ 𝔤) [L.IsCartanSubalgebra]
    (σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) (v : 𝔤) (core_arithmetic_eq_lem_15176 : σ v ∈ L) (hc : (LieSubalgebra.engel ℂ v).IsCartanSubalgebra)
    (x : 𝔤) : x ∈ LieSubalgebra.engel ℂ v ↔ σ x ∈ L := by
  have h_step_hyp_41426 : ∀ h ∈ L, σ.symm h ∈ LieSubalgebra.engel ℂ v := by
    intro h hh
    have h1 : h ∈ LieSubalgebra.engel ℂ (σ v) := by
      rw [LieSubalgebra.mem_engel_iff]
      exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact linear_recurrence_eq_zero_lem_86 L _ core_arithmetic_eq_lem_15176 _ hh⟩
    have h2 := linear_recurrence_mem_lem_56 σ.symm (σ v) h h1
    rwa [LieEquiv.symm_apply_apply] at h2
  constructor
  · intro hx
    rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := L), LieSubalgebra.mem_normalizer_iff]
    intro h hh
    have h3 : ⁅x, σ.symm h⁆ = 0 := by
      haveI := hc
      exact linear_recurrence_eq_zero_lem_86 (LieSubalgebra.engel ℂ v) _ hx _ (h_step_hyp_41426 h hh)
    have h4 : ⁅σ x, h⁆ = σ ⁅x, σ.symm h⁆ := by rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply]
    rw [h4, h3, map_zero]; exact L.zero_mem
  · intro hx
    have := h_step_hyp_41426 _ hx
    rwa [LieEquiv.symm_apply_apply] at this

theorem linear_recurrence_prop_lem_42 (x : 𝔤) (hx : LieAlgebra.IsRegular ℂ x) :
    (LieSubalgebra.engel ℂ x).IsCartanSubalgebra := by
  have h : (Module.finrank ℂ 𝔤 : Cardinal) ≤ Cardinal.mk ℂ :=
    Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.mp inferInstance)
  refine ⟨?_, LieSubalgebra.normalizer_engel _ _⟩
  apply LieSubalgebra.isNilpotent_of_forall_le_engel
  intro y hy
  set WittSubspaceNs304 : {LieSubalgebra.engel ℂ z | z ∈ LieSubalgebra.engel ℂ x} :=
    ⟨LieSubalgebra.engel ℂ x, x, LieSubalgebra.self_mem_engel _ _, rfl⟩
  suffices IsBot WittSubspaceNs304 from @this ⟨LieSubalgebra.engel ℂ y, y, hy, rfl⟩
  apply LieAlgebra.engel_isBot_of_isMin h (LieSubalgebra.engel ℂ x) WittSubspaceNs304 le_rfl
  rintro ⟨_, y, hy, rfl⟩ hyx
  suffices Module.finrank ℂ (LieSubalgebra.engel ℂ x) ≤ Module.finrank ℂ (LieSubalgebra.engel ℂ y) by
    suffices LieSubalgebra.engel ℂ y = LieSubalgebra.engel ℂ x from this.ge
    apply LieSubalgebra.toSubmodule_injective
    exact Submodule.eq_of_le_of_finrank_le hyx this
  rw [(LieAlgebra.isRegular_iff_finrank_engel_eq_rank ℂ x).mp hx]
  apply LieAlgebra.rank_le_finrank_engel

theorem linear_recurrence_mem_lem_126 [LieAlgebra.IsKilling ℂ 𝔤] (L : LieSubalgebra ℂ 𝔤) [L.IsCartanSubalgebra] (v : 𝔤)
    (core_arithmetic_eq_lem_15176 : v ∈ IsAbsIffPred18 L) (hc : (LieSubalgebra.engel ℂ v).IsCartanSubalgebra) :
    finrankDef_6 '' IsAbsIffPred18 L ∈ nhds (finrankDef_6 v) := by
  obtain ⟨σ, hσ, h_step_hyp_22064⟩ := core_arithmetic_eq_lem_15176
  have hz : LieSubalgebra.engel ℂ (σ v) = L := by
    ext x
    constructor
    · intro hx
      have h1 := linear_recurrence_mem_lem_56 σ.symm (σ v) x hx
      rw [LieEquiv.symm_apply_apply] at h1
      have := (linear_recurrence_iff_lem_34 L σ v h_step_hyp_22064 hc _).mp h1
      rwa [LieEquiv.apply_symm_apply] at this
    · intro hx
      rw [LieSubalgebra.mem_engel_iff]
      exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact linear_recurrence_eq_zero_lem_86 L _ h_step_hyp_22064 _ hx⟩
  have h0 := abs_exists_lem_328 L (σ v) h_step_hyp_22064 hz
  have hsub : {v : 𝔤 | ∃ w : List 𝔤, (∀ a ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 a)) ∧
      ∃ z ∈ L, v = (w.map finrankSumDef).prod z} ⊆ IsAbsIffPred18 L := by
    rintro _ ⟨w, hw, z, h_mem_hyp_3538, rfl⟩
    refine ⟨(absDef_330 w hw).symm, linear_recurrence_prop_lem_178 w hw, ?_⟩
    rw [← linear_recurrence_eq_lem_272 w hw, LieEquiv.symm_apply_apply]; exact h_mem_hyp_3538
  have h1 : finrankDef_6 '' IsAbsIffPred18 L ∈ nhds (finrankDef_6 (σ v)) :=
    Filter.mem_of_superset h0 (Set.image_mono hsub)
  let T : (Fin (Module.finrank ℂ 𝔤) → ℂ) ≃L[ℂ] (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
    ((finrankDef_6.symm.trans σ.symm.toLinearEquiv).trans finrankDef_6).toContinuousLinearEquiv
  have hT : ∀ u, T (finrankDef_6 u) = finrankDef_6 (σ.symm u) := fun u => by
    simp [T]
  have h2 : T '' (finrankDef_6 '' IsAbsIffPred18 L) ∈ nhds (T (finrankDef_6 (σ v))) :=
    T.toHomeomorph.isOpenMap.image_mem_nhds h1
  rw [hT, LieEquiv.symm_apply_apply] at h2
  refine Filter.mem_of_superset h2 ?_
  rintro _ ⟨_, ⟨u, ⟨τ, hτ, h_step_hyp_13324⟩, rfl⟩, rfl⟩
  refine ⟨σ.symm u, ⟨σ.trans τ, linear_recurrence_eq_lem_744 hσ hτ, ?_⟩, (hT u).symm⟩
  rw [LieEquiv.trans_apply, LieEquiv.apply_symm_apply]; exact h_step_hyp_13324

end Core

section Line
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

theorem coeff_iff_lem_26 (x : 𝔤) : LieAlgebra.IsRegular ℂ x ↔
    (LieAlgebra.ad ℂ 𝔤 x).charpoly.coeff (LieAlgebra.rank ℂ 𝔤) ≠ 0 := by
  rw [LieAlgebra.isRegular_iff_natTrailingDegree_charpoly_eq_rank]
  have hle := LieAlgebra.rank_le_natTrailingDegree_charpoly_ad ℂ x
  constructor
  · intro h
    rw [← h]
    exact mt Polynomial.trailingCoeff_eq_zero.mp (LinearMap.charpoly_monic _).ne_zero
  · intro h
    exact le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero h) hle

theorem coeff_eq_of_poly_lem_4 (a d : 𝔤) (k : ℕ) : ∃ q : Polynomial ℂ, ∀ τ : ℂ,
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

theorem linear_recurrence_mem_of_finrank_lem (a b : 𝔤) (hb : LieAlgebra.IsRegular ℂ b)
    (N : Set (Fin (Module.finrank ℂ 𝔤) → ℂ)) (hN : N ∈ nhds (finrankDef_6 a)) :
    ∃ τ : ℂ, LieAlgebra.IsRegular ℂ (τ • (b - a) + a) ∧ finrankDef_6 (τ • (b - a) + a) ∈ N := by
  obtain ⟨q, h_step_hyp_14030⟩ := coeff_eq_of_poly_lem_4 a (b - a) (LieAlgebra.rank ℂ 𝔤)
  have polynomial_rings_eq_lem_774 : q.eval 1 ≠ 0 := by
    rw [h_step_hyp_14030, one_smul, sub_add_cancel]; exact (coeff_iff_lem_26 b).mp hb
  have hq : q ≠ 0 := by intro h; rw [h] at polynomial_rings_eq_lem_774; simp at polynomial_rings_eq_lem_774
  have hfin := Polynomial.finite_setOfPred_isRoot hq
  have hcont : Continuous fun τ : ℂ => finrankDef_6 a + τ • (finrankDef_6 b - finrankDef_6 a) := by fun_prop
  have h1 : ∀ᶠ τ in nhdsWithin (0 : ℂ) {0}ᶜ, finrankDef_6 a + τ • (finrankDef_6 b - finrankDef_6 a) ∈ N := by
    apply eventually_nhdsWithin_of_eventually_nhds
    apply hcont.continuousAt.preimage_mem_nhds
    simpa using hN
  have h2 : ∀ᶠ τ in nhdsWithin (0 : ℂ) {0}ᶜ, τ ∉ {x | q.IsRoot x} \ {0} := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (hfin.subset Set.diff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  have h3 : ∀ᶠ τ in nhdsWithin (0 : ℂ) {0}ᶜ, τ ≠ 0 := self_mem_nhdsWithin
  obtain ⟨τ, h_le_hyp_11726, h_step_hyp_45300, h_le_hyp_8702⟩ := (h1.and (h2.and h3)).exists
  refine ⟨τ, ?_, ?_⟩
  · rw [coeff_iff_lem_26, ← h_step_hyp_14030]
    intro h; exact h_step_hyp_45300 ⟨h, h_le_hyp_8702⟩
  · have : finrankDef_6 (τ • (b - a) + a) = finrankDef_6 a + τ • (finrankDef_6 b - finrankDef_6 a) := by
      rw [map_add, map_smul, map_sub, add_comm]
    rw [this]; exact h_le_hyp_11726

theorem linear_recurrence_mem_lem_38 [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra] (u : 𝔤)
    (hu : LieAlgebra.IsRegular ℂ u) : u ∈ IsAbsIffPred18 H := by
  have hrefl : IsLinearRecurrenceExistsPred50 (LieEquiv.refl : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) := ⟨[], fun e he => by simp at he, fun x => rfl⟩
  have hinj := (finrankDef_6 (𝔤 := 𝔤)).injective
  have hA1 : ∀ v, v ∈ IsAbsIffPred18 H → LieAlgebra.IsRegular ℂ v →
      ∀ᶠ p' in nhds (finrankDef_6 v), ∀ v', finrankDef_6 v' = p' → v' ∈ IsAbsIffPred18 H := by
    intro v core_arithmetic_eq_lem_15176 hr
    refine Filter.mem_of_superset (linear_recurrence_mem_lem_126 H v core_arithmetic_eq_lem_15176 (linear_recurrence_prop_lem_42 v hr)) ?_
    rintro _ ⟨v'', hv'', rfl⟩ v' hv'
    rw [hinj hv']; exact hv''
  have hA2 : ∀ v, v ∉ IsAbsIffPred18 H → LieAlgebra.IsRegular ℂ v →
      ∀ᶠ p' in nhds (finrankDef_6 v), ∀ v', finrankDef_6 v' = p' → LieAlgebra.IsRegular ℂ v' → v' ∉ IsAbsIffPred18 H := by
    intro v core_arithmetic_eq_lem_15176 hr
    haveI hL := linear_recurrence_prop_lem_42 v hr
    refine Filter.mem_of_superset (linear_recurrence_mem_lem_126 (LieSubalgebra.engel ℂ v) v
      ⟨LieEquiv.refl, hrefl, LieSubalgebra.self_mem_engel ℂ v⟩ hL) ?_
    rintro _ ⟨v'', ⟨σ, hσ, h_step_hyp_22064⟩, rfl⟩ v' hv' hr' ⟨ψ, hψ, h_step_hyp_34334⟩
    have he : v' = v'' := hinj hv'
    subst he
    have hc' := linear_recurrence_prop_lem_42 v' hr'
    have h1 : σ.symm v ∈ LieSubalgebra.engel ℂ v' :=
      (linear_recurrence_iff_lem_34 (LieSubalgebra.engel ℂ v) σ v' h_step_hyp_22064 hc' _).mpr
        (by rw [LieEquiv.apply_symm_apply]; exact LieSubalgebra.self_mem_engel ℂ v)
    have h2 : ψ (σ.symm v) ∈ H := (linear_recurrence_iff_lem_34 H ψ v' h_step_hyp_34334 hc' _).mp h1
    exact core_arithmetic_eq_lem_15176 ⟨σ.symm.trans ψ, linear_recurrence_eq_lem_744 (linear_recurrence_eq_lem_216 hσ) hψ, h2⟩
  obtain ⟨h0, infPlaceFinPlaceDiscrDef, hreg⟩ := linear_recurrence_exists_lem_58 𝔤 H
  have hc0 : (LieSubalgebra.engel ℂ h0).IsCartanSubalgebra := by rw [hreg]; infer_instance
  obtain ⟨h_lt_hyp_930, hr1, hm1⟩ := linear_recurrence_mem_of_finrank_lem h0 u hu _ (linear_recurrence_mem_lem_126 H h0 ⟨LieEquiv.refl, hrefl, infPlaceFinPlaceDiscrDef⟩ hc0)
  set h1 := h_lt_hyp_930 • (u - h0) + h0
  have h_step_hyp_26740 : h1 ∈ IsAbsIffPred18 H := by obtain ⟨v, core_arithmetic_eq_lem_15176, h_val_hyp_16⟩ := hm1; rw [← hinj h_val_hyp_16]; exact core_arithmetic_eq_lem_15176
  by_contra hnot
  obtain ⟨q, h_step_hyp_14030⟩ := coeff_eq_of_poly_lem_4 h1 (u - h1) (LieAlgebra.rank ℂ 𝔤)
  have polynomial_rings_eq_lem_774 : q.eval 1 ≠ 0 := by
    rw [h_step_hyp_14030, one_smul, sub_add_cancel]; exact (coeff_iff_lem_26 u).mp hu
  have hq : q ≠ 0 := by intro h; rw [h] at polynomial_rings_eq_lem_774; simp at polynomial_rings_eq_lem_774
  have h_not_hyp_58 : ∀ τ, ¬ q.IsRoot τ → LieAlgebra.IsRegular ℂ (τ • (u - h1) + h1) := fun τ h => by
    rw [coeff_iff_lem_26, ← h_step_hyp_14030]; exact h
  have hℓ : ∀ τ : ℂ, finrankDef_6 (τ • (u - h1) + h1) = finrankDef_6 h1 + τ • (finrankDef_6 u - finrankDef_6 h1) :=
    fun τ => by rw [map_add, map_smul, map_sub, add_comm]
  have hcont : Continuous fun τ : ℂ => finrankDef_6 (τ • (u - h1) + h1) := by
    simp_rw [hℓ]; fun_prop
  have hT : IsPreconnected ({τ | q.IsRoot τ}ᶜ : Set ℂ) :=
    (Set.Countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (Polynomial.finite_setOfPred_isRoot hq).countable
      ).isConnected.isPreconnected
  let A1 : Set (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
    {p | ∀ᶠ p' in nhds p, ∀ v', finrankDef_6 v' = p' → v' ∈ IsAbsIffPred18 H}
  let A2 : Set (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
    {p | ∀ᶠ p' in nhds p, ∀ v', finrankDef_6 v' = p' → LieAlgebra.IsRegular ℂ v' → v' ∉ IsAbsIffPred18 H}
  have h_step_hyp_37896 : IsOpen ((fun τ : ℂ => finrankDef_6 (τ • (u - h1) + h1)) ⁻¹' A1) :=
    isOpen_setOf_eventually_nhds.preimage hcont
  have h_step_hyp_5546 : IsOpen ((fun τ : ℂ => finrankDef_6 (τ • (u - h1) + h1)) ⁻¹' A2) :=
    isOpen_setOf_eventually_nhds.preimage hcont
  have hcover : {τ | q.IsRoot τ}ᶜ ⊆ (fun τ : ℂ => finrankDef_6 (τ • (u - h1) + h1)) ⁻¹' A1 ∪
      (fun τ : ℂ => finrankDef_6 (τ • (u - h1) + h1)) ⁻¹' A2 := by
    intro τ hτ
    by_cases core_arithmetic_eq_lem_15176 : τ • (u - h1) + h1 ∈ IsAbsIffPred18 H
    · exact Or.inl (hA1 _ core_arithmetic_eq_lem_15176 (h_not_hyp_58 τ hτ))
    · exact Or.inr (hA2 _ core_arithmetic_eq_lem_15176 (h_not_hyp_58 τ hτ))
  have hne1 : ({τ | q.IsRoot τ}ᶜ ∩ (fun τ : ℂ => finrankDef_6 (τ • (u - h1) + h1)) ⁻¹' A1).Nonempty := by
    have h_mem_hyp_1826 : ¬ q.IsRoot 0 := by
      intro h
      rw [Polynomial.IsRoot, h_step_hyp_14030, zero_smul, zero_add] at h
      exact ((coeff_iff_lem_26 h1).mp hr1) h
    refine ⟨0, h_mem_hyp_1826, ?_⟩
    show (finrankDef_6 ((0 : ℂ) • (u - h1) + h1)) ∈ A1
    rw [zero_smul, zero_add]
    exact hA1 _ h_step_hyp_26740 hr1
  have hne2 : ({τ | q.IsRoot τ}ᶜ ∩ (fun τ : ℂ => finrankDef_6 (τ • (u - h1) + h1)) ⁻¹' A2).Nonempty := by
    refine ⟨1, fun h => polynomial_rings_eq_lem_774 h, ?_⟩
    show (finrankDef_6 ((1 : ℂ) • (u - h1) + h1)) ∈ A2
    rw [one_smul, sub_add_cancel]
    exact hA2 _ hnot hu
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := hT _ _ h_step_hyp_37896 h_step_hyp_5546 hcover hne1 hne2
  have hr := h_not_hyp_58 τ hτ
  exact (hτ2.self_of_nhds _ rfl hr) (hτ1.self_of_nhds _ rfl)

end Line

theorem linear_recurrence_eq_lem_290 : LinearRecurrenceStruct14 := by
  intro 𝔤 _ _ _ _ H _ y hK
  have hrefl : IsLinearRecurrenceExistsPred50 (LieEquiv.refl : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) := ⟨[], fun e he => by simp at he, fun x => rfl⟩
  haveI := hK
  have hN := linear_recurrence_mem_lem_126 (LieSubalgebra.engel ℂ y) y ⟨LieEquiv.refl, hrefl, LieSubalgebra.self_mem_engel ℂ y⟩ hK
  obtain ⟨b, hb⟩ := LieAlgebra.exists_isRegular ℂ 𝔤
  obtain ⟨τ, hr, hm⟩ := linear_recurrence_mem_of_finrank_lem y b hb _ hN
  obtain ⟨v, ⟨σ, hσ, h_step_hyp_22064⟩, h_val_hyp_16⟩ := hm
  have core_arithmetic_eq_lem_15176 : v = τ • (b - y) + y := finrankDef_6.injective h_val_hyp_16
  subst core_arithmetic_eq_lem_15176
  obtain ⟨ψ, hψ, h_step_hyp_34334⟩ := linear_recurrence_mem_lem_38 H _ hr
  have hc' := linear_recurrence_prop_lem_42 _ hr
  have h1 : σ.symm y ∈ LieSubalgebra.engel ℂ (τ • (b - y) + y) :=
    (linear_recurrence_iff_lem_34 (LieSubalgebra.engel ℂ y) σ _ h_step_hyp_22064 hc' _).mpr
      (by rw [LieEquiv.apply_symm_apply]; exact LieSubalgebra.self_mem_engel ℂ y)
  have h2 : ψ (σ.symm y) ∈ H := (linear_recurrence_iff_lem_34 H ψ _ h_step_hyp_34334 hc' _).mp h1
  obtain ⟨w, hw, h_eq_hyp_9176⟩ := linear_recurrence_eq_lem_744 (linear_recurrence_eq_lem_216 hσ) hψ
  refine ⟨w, hw, ?_⟩
  rw [← linear_recurrence_eq_lem_272 w hw, ← h_eq_hyp_9176]
  exact h2

theorem linear_recurrence_eq_lem_422 : IsArtinGaloisExistsPred68 := finrank_eq_lem_302 linear_recurrence_eq_lem_290

end PureShimura.BinaryPolynomial
