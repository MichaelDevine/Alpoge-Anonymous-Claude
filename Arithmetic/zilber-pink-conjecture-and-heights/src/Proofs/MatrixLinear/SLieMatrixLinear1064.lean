import Mathlib
import Proofs.ArtinGalois.SMatrixLinearLe
import Proofs.ArtinGalois.ArtinGaloisConvNsConvArtinGalois942
import Proofs.CoreArithmetic.MCoreArithmeticEqPart5

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.S

namespace MatrixLinearLieNs

section Lie

variable {C : Type} [Field C] [CharZero C]

theorem matrix_linear_prop_lem_1064 (P : (Fin 3 → C) → Prop) (matrix_linear_le_lem_250 : ∀ p q, P p → P q → P (p + q))
    (supp_deg_mem_lem : ∀ (t : C) p, P p → P (t • p)) (h0 : P ![1, 0, 0]) (h1 : P ![0, 1, 0])
    (h2 : P ![0, 0, 1]) : ∀ p, P p := by
  intro p
  have e : p = p 0 • ![1, 0, 0] + p 1 • ![0, 1, 0] + p 2 • ![0, 0, 1] := by
    ext j; fin_cases j <;> simp
  rw [e]
  exact matrix_linear_le_lem_250 _ _ (matrix_linear_le_lem_250 _ _ (supp_deg_mem_lem _ _ h0) (supp_deg_mem_lem _ _ h1)) (supp_deg_mem_lem _ _ h2)

theorem matrix_linear_eq_zero_lem_1138 (p : Fin 3 → C) : matrix_linear_le_of_matrix_lem_2 p 0 = 0 := by
  ext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2]

theorem matrix_linear_eq_zero_lem_1302 (p : Fin 3 → C) : matrix_linear_le_of_matrix_lem_2 0 p = 0 := by
  ext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2]

theorem matrix_linear_lt_lem_372 : matrix_linear_le_of_matrix_lem_2 (![1, 0, 0] : Fin 3 → C) ![0, 1, 0] = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2]

theorem matrix_linear_lt_lem_426 : (1 / 2 : C) • matrix_linear_le_of_matrix_lem_2 (![1, 0, 0] : Fin 3 → C) ![0, 0, 1] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2]

theorem matrix_linear_lt_lem_324 : (-1 : C) • matrix_linear_le_of_matrix_lem_2 (![0, 0, 1] : Fin 3 → C) ![0, 1, 0] = ![0, 0, 1] := by
  ext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2]

theorem matrix_linear_ne_zero_lem_366 : (-1 / 2 : C) • matrix_linear_le_of_matrix_lem_2 (![0, 0, 1] : Fin 3 → C) ![1, 0, 0] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2]

theorem matrix_linear_prop_lem_2242 (P : (Fin 3 → C) → Prop) (matrix_linear_le_lem_250 : ∀ p q, P p → P q → P (p + q))
    (supp_deg_mem_lem : ∀ (t : C) p, P p → P (t • p)) (h_step_hyp_47926 : ∀ r p, P p → P (matrix_linear_le_of_matrix_lem_2 r p)) (p : Fin 3 → C)
    (hp : P p) (coeff_ne_zero_of_val_lem : p ≠ 0) : ∀ q, P q := by
  have he0 : P ![1, 0, 0] := by
    by_cases h2 : p 2 = 0
    · by_cases h1 : p 1 = 0
      · have h0 : p 0 ≠ 0 := by
          intro h0; apply coeff_ne_zero_of_val_lem; ext j; fin_cases j <;> simp [h0, h1, h2]
        have e : ((p 0)⁻¹ : C) • p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [h0, h1, h2]
        rw [← e]; exact supp_deg_mem_lem _ _ hp
      · have e : ((p 1)⁻¹ : C) • matrix_linear_le_of_matrix_lem_2 ![1, 0, 0] p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2, h1, h2]
        rw [← e]; exact supp_deg_mem_lem _ _ (h_step_hyp_47926 _ _ hp)
    · have e : ((2 * p 2)⁻¹ : C) • matrix_linear_le_of_matrix_lem_2 ![1, 0, 0] (matrix_linear_le_of_matrix_lem_2 ![1, 0, 0] p) = ![1, 0, 0] := by
        ext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2] <;> field_simp
      rw [← e]; exact supp_deg_mem_lem _ _ (h_step_hyp_47926 _ _ (h_step_hyp_47926 _ _ hp))
  have he1 : P ![0, 1, 0] := by
    rw [← matrix_linear_ne_zero_lem_366]; exact supp_deg_mem_lem _ _ (h_step_hyp_47926 _ _ he0)
  have matrix_linear_eq_lem_6442 : P ![0, 0, 1] := by
    rw [← matrix_linear_lt_lem_324]; exact supp_deg_mem_lem _ _ (h_step_hyp_47926 _ _ he1)
  exact matrix_linear_prop_lem_1064 P matrix_linear_le_lem_250 supp_deg_mem_lem he0 he1 matrix_linear_eq_lem_6442

variable {ι : Type}

theorem matrix_linear_mem_of_submodule_lem_160 (h : Submodule C (ι → Fin 3 → C)) (h_step_hyp_47926 : ∀ u ∈ h, ∀ v ∈ h, matrixDef_452 u v ∈ h)
    (hsurj : ∀ (i : ι) (q : Fin 3 → C), ∃ u ∈ h, u i = q) (i k : ι)
    (det_exists_lem_30 : ∀ u ∈ h, u i = 0 → u k = 0) :
    ∃ θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C),
      (∀ p q, θ (matrix_linear_le_of_matrix_lem_2 p q) = matrix_linear_le_of_matrix_lem_2 (θ p) (θ q)) ∧ ∀ u ∈ h, u k = θ (u i) := by
  choose F hFg hFi using fun p => hsurj i p
  have key : ∀ u ∈ h, F (u i) k = u k := by
    intro u hu
    have hd := h.sub_mem (hFg (u i)) hu
    have := det_exists_lem_30 _ hd (by rw [Pi.sub_apply, hFi, sub_self])
    rwa [Pi.sub_apply, sub_eq_zero] at this
  let L : (Fin 3 → C) →ₗ[C] (Fin 3 → C) :=
    { toFun := fun p => F p k
      map_add' := fun p q => by
        have := key _ (h.add_mem (hFg p) (hFg q))
        simp only [Pi.add_apply, hFi] at this
        exact this
      map_smul' := fun t p => by
        have := key _ (h.smul_mem t (hFg p))
        simp only [Pi.smul_apply, hFi] at this
        exact this }
  have hL : ∀ p, L p = F p k := fun _ => rfl
  have h_surj_hyp_68 : Function.Surjective L := by
    intro q
    obtain ⟨u, hu, h_le_hyp_7606⟩ := hsurj k q
    exact ⟨u i, by rw [hL, key u hu, h_le_hyp_7606]⟩
  have h_inj_hyp_92 : Function.Injective L := LinearMap.injective_iff_surjective.mpr h_surj_hyp_68
  have hbij : Function.Bijective L := ⟨h_inj_hyp_92, h_surj_hyp_68⟩
  refine ⟨LinearEquiv.ofBijective L hbij, fun p q => ?_, fun u hu => ?_⟩
  · simp only [LinearEquiv.ofBijective_apply, hL]
    have := key _ (h_step_hyp_47926 _ (hFg p) _ (hFg q))
    simp only [matrixDef_452, hFi] at this
    exact this
  · simp only [LinearEquiv.ofBijective_apply, hL]
    exact (key u hu).symm

theorem matrix_linear_eq_of_submodule_lem_100 [Fintype ι] (h : Submodule C (ι → Fin 3 → C))
    (h_step_hyp_47926 : ∀ u ∈ h, ∀ v ∈ h, matrixDef_452 u v ∈ h)
    (hsurj : ∀ (i : ι) (q : Fin 3 → C), ∃ u ∈ h, u i = q)
    (hN : ∀ i k : ι, i ≠ k → ∃ u ∈ h, u i = 0 ∧ u k ≠ 0) : h = ⊤ := by
  classical
  have polynomial_rings_prop_lem_452 : ∀ a b : ι, a ≠ b → ∀ p, ∃ u ∈ h, u a = 0 ∧ u b = p := by
    intro a b hab
    obtain ⟨u0, hu0, h_step_hyp_5742, h_step_hyp_46038⟩ := hN a b hab
    refine matrix_linear_prop_lem_2242 (fun q => ∃ u ∈ h, u a = 0 ∧ u b = q) ?_ ?_ ?_ (u0 b)
      ⟨u0, hu0, h_step_hyp_5742, rfl⟩ h_step_hyp_46038
    · rintro p q ⟨u, hu, ha, hb⟩ ⟨u', hu', ha', hb'⟩
      exact ⟨u + u', h.add_mem hu hu', by simp [ha, ha'], by simp [hb, hb']⟩
    · rintro t p ⟨u, hu, ha, hb⟩
      exact ⟨t • u, h.smul_mem t hu, by simp [ha], by simp [hb]⟩
    · rintro r p ⟨u, hu, ha, hb⟩
      obtain ⟨w, hw, hwb⟩ := hsurj b r
      refine ⟨matrixDef_452 w u, h_step_hyp_47926 _ hw _ hu, ?_, ?_⟩
      · simp only [matrixDef_452, ha, matrix_linear_eq_zero_lem_1138]
      · simp only [matrixDef_452, hb, hwb]
  have convexMeasureDef_712 : ∀ (A : Finset ι) (b : ι), b ∉ A → ∀ p, ∃ u ∈ h, u b = p ∧ ∀ a ∈ A, u a = 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro b _ p
      obtain ⟨u, hu, hb⟩ := hsurj b p
      exact ⟨u, hu, hb, by simp⟩
    | @insert a A h_le_hyp_12114 ih =>
      intro b hb
      have hba : b ≠ a := fun e => hb (e ▸ Finset.mem_insert_self _ _)
      have h_mvpoly_poly_mem_hyp_4 : b ∉ A := fun e => hb (Finset.mem_insert_of_mem e)
      have key : ∀ r q, ∃ u ∈ h, u b = matrix_linear_le_of_matrix_lem_2 r q ∧ ∀ x ∈ insert a A, u x = 0 := by
        intro r q
        obtain ⟨w, hw, hwb, h_step_hyp_3576⟩ := ih b h_mvpoly_poly_mem_hyp_4 r
        obtain ⟨z, hz, hza, hzb⟩ := polynomial_rings_prop_lem_452 a b (Ne.symm hba) q
        refine ⟨matrixDef_452 w z, h_step_hyp_47926 _ hw _ hz, by simp only [matrixDef_452, hwb, hzb], ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with hx | hx
        · subst hx; simp only [matrixDef_452, hza, matrix_linear_eq_zero_lem_1138]
        · simp only [matrixDef_452, h_step_hyp_3576 x hx, matrix_linear_eq_zero_lem_1302]
      refine matrix_linear_prop_lem_1064 (fun q => ∃ u ∈ h, u b = q ∧ ∀ x ∈ insert a A, u x = 0)
        ?_ ?_ ?_ ?_ ?_
      · rintro p q ⟨u, hu, hb1, hb2⟩ ⟨u', hu', h_le_hyp_7696, hb2'⟩
        exact ⟨u + u', h.add_mem hu hu', by simp [hb1, h_le_hyp_7696],
          fun x hx => by simp [hb2 x hx, hb2' x hx]⟩
      · rintro t p ⟨u, hu, hb1, hb2⟩
        exact ⟨t • u, h.smul_mem t hu, by simp [hb1], fun x hx => by simp [hb2 x hx]⟩
      · obtain ⟨u, hu, hb1, hb2⟩ := key ![1, 0, 0] ![0, 1, 0]
        exact ⟨u, hu, hb1.trans matrix_linear_lt_lem_372, hb2⟩
      · obtain ⟨u, hu, hb1, hb2⟩ := key ![1, 0, 0] ![0, 0, 1]
        exact ⟨(1 / 2 : C) • u, h.smul_mem _ hu, by rw [Pi.smul_apply, hb1, matrix_linear_lt_lem_426],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
      · obtain ⟨u, hu, hb1, hb2⟩ := key ![0, 0, 1] ![0, 1, 0]
        exact ⟨(-1 : C) • u, h.smul_mem _ hu, by rw [Pi.smul_apply, hb1, matrix_linear_lt_lem_324],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
  rw [eq_top_iff]
  intro v _
  rw [← Finset.univ_sum_single v]
  refine h.sum_mem fun b _ => ?_
  obtain ⟨u, hu, hb, hz⟩ := convexMeasureDef_712 (Finset.univ.erase b) b (by simp) (v b)
  have e : u = Pi.single b (v b) := by
    funext x
    by_cases hx : x = b
    · subst hx; simp [hb]
    · rw [hz x (by simp [hx]), Pi.single_eq_of_ne hx]
  rw [← e]; exact hu

end Lie

end MatrixLinearLieNs

theorem matrix_linear_eq_lem_5144 : TensorLiouvilleNs66.S.ArtinGaloisNs2390 := by
  intro C _ _ ι _ h h_step_hyp_47926 coeff_ne_zero_of_val_lem hsurj
  classical
  by_contra hcon
  apply coeff_ne_zero_of_val_lem
  refine MatrixLinearLieNs.matrix_linear_eq_of_submodule_lem_100 h h_step_hyp_47926 hsurj fun i k hik => ?_
  by_contra hno
  push_neg at hno
  exact hcon ⟨i, k, hik, MatrixLinearLieNs.matrix_linear_mem_of_submodule_lem_160 h h_step_hyp_47926 hsurj i k hno⟩

end TensorLiouvilleNs66.S

namespace TensorLiouvilleNs66.S

namespace MatrixLinearLieNs

section Omega

variable {C K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem matrix_coeff_eq_zero_of_sum_lem (u : ι → Fin 3 → C) (i : ι) (j : Fin 3) :
    IsCoreArithmeticEqPred10 C K ι u i j = algebraMap C K (u i j) := rfl

theorem matrix_linear_eq_zero_lem_1348 (h3f : ArtinGaloisStruct474) (t l s r : K) : omega (C := C) t l s r 0 = 0 := by
  have e := h3f C K t l s r 1 0 0
  simpa using e

def matrixDef_792 (h3f : ArtinGaloisStruct474) (t l s r : ι → K) : Derivation C K K →ₗ[K] (ι → Fin 3 → K) where
  toFun δ := artinGaloisDef_1074 t l s r δ
  map_add' δ δ' := by
    funext i
    have e := h3f C K (t i) (l i) (s i) (r i) 1 δ δ'
    simpa [artinGaloisDef_1074] using e
  map_smul' f δ := by
    funext i
    have e := h3f C K (t i) (l i) (s i) (r i) f δ 0
    simpa [artinGaloisDef_1074, matrix_linear_eq_zero_lem_1348 h3f] using e

theorem matrix_linear_eq_lem_5224 (h3f : ArtinGaloisStruct474) (t l s r : ι → K) (δ : Derivation C K K) :
    matrixDef_792 h3f t l s r δ = artinGaloisDef_1074 t l s r δ := rfl

theorem matrix_linear_eq_lem_184 (h3f : ArtinGaloisStruct474) (t l s r : ι → K) :
    submoduleDef_30 C t l s r = LinearMap.range (matrixDef_792 (C := C) h3f t l s r) := by
  unfold submoduleDef_30
  rw [show Set.range (artinGaloisDef_1074 (C := C) t l s r) = Set.range (matrixDef_792 (C := C) h3f t l s r) from rfl,
    ← LinearMap.coe_range, Submodule.span_eq]

theorem matrix_linear_eq_lem_6202 (h3f : ArtinGaloisStruct474) (t l s r : ι → K) (v : ι → Fin 3 → K) :
    v ∈ submoduleDef_30 C t l s r ↔ ∃ δ : Derivation C K K, artinGaloisDef_1074 t l s r δ = v := by
  rw [matrix_linear_eq_lem_184 h3f]; rfl

theorem matrix_linear_eq_lem_8840 (u v : Fin 3 → C) :
    matrix_linear_le_of_matrix_lem_2 (fun j => algebraMap C K (u j)) (fun j => algebraMap C K (v j)) =
      fun j => algebraMap C K (matrix_linear_le_of_matrix_lem_2 u v j) := by
  funext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2, map_ofNat]

theorem submodule_sum_eq_lem_4 [Fintype ι] : Submodule.span K (Set.range (IsCoreArithmeticEqPred10 C K ι)) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro v _
  have e : v = ∑ i, ∑ j : Fin 3, v i j • IsCoreArithmeticEqPred10 C K ι (fun a b => if a = i ∧ b = j then (1 : C) else 0) := by
    funext a b
    simp [matrix_coeff_eq_zero_of_sum_lem, Finset.sum_apply, ite_and, apply_ite (algebraMap C K), Finset.sum_ite_eq]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem matrix_linear_eq_zero_lem_1108 (h3a : ArtinGaloisStruct122) {t l s r : ι → K} {CoreArithmeticNs3580 : Set (Derivation C K K)}
    (hs : Std C K ι t l s r CoreArithmeticNs3580) (D : Derivation C K K) (hD : D ∈ CoreArithmeticNs3580) :
    artinGaloisDef_1074 t l s r D = 0 := by
  funext i
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940⟩ := hs.mvpoly_poly_exists_lem_76 D hD i
  exact h3a C K (t i) (l i) (s i) (r i) D (hs.artin_galois_ne_zero_lem_200 i) e1 e2 matrix_linear_eq_lem_9940

end Omega

end MatrixLinearLieNs

open MatrixLinearLieNs in
theorem matrix_linear_eq_lem_4288 (h_step_hyp_10710 : FinrankStruct8) (h3a : ArtinGaloisStruct122) (h3f : ArtinGaloisStruct474) : CardStruct122 := by
  intro C K _ _ _ _ _ _ ι _ t l s r CoreArithmeticNs3580 hs hr hU
  obtain ⟨hfin, hle⟩ := h_step_hyp_10710 C K hs.fg
  obtain ⟨D, hD, hD0⟩ := hs.ne
  set ω := matrixDef_792 (C := C) h3f t l s r
  have hsurj : LinearMap.range ω = ⊤ := by rw [← matrix_linear_eq_lem_184 h3f]; exact hU
  have det_exists_lem_30 : LinearMap.ker ω ≠ ⊥ := by
    intro hb
    apply hD0
    have : D ∈ LinearMap.ker ω := matrix_linear_eq_zero_lem_1108 h3a hs D hD
    rw [hb] at this
    exact this
  have hrn := LinearMap.finrank_range_add_finrank_ker ω
  rw [hsurj, finrank_top] at hrn
  have hpos : 0 < Module.finrank K (LinearMap.ker ω) := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    exact det_exists_lem_30 (Submodule.finrank_eq_zero.mp h0)
  have hdim : Module.finrank K (ι → Fin 3 → K) = Fintype.card ι * 3 := by
    simp [Module.finrank_pi_fintype]
  have h1 : ((Module.finrank K (Derivation C K K) : ℕ) : ℕ∞) ≤ 3 * (Fintype.card ι : ℕ∞) :=
    hle.trans hr
  have h2 : Module.finrank K (Derivation C K K) ≤ 3 * Fintype.card ι := by exact_mod_cast h1
  omega

open MatrixLinearLieNs in
theorem matrix_linear_eq_lem_11700 (h_step_hyp_50878 : CardStruct122) : CardStruct154 := by
  intro C K _ _ _ _ _ _ ι _ t l s r CoreArithmeticNs3580 hs hr htop
  apply h_step_hyp_50878 C K ι t l s r CoreArithmeticNs3580 hs hr
  rw [eq_top_iff, ← submodule_sum_eq_lem_4 (C := C) (K := K) (ι := ι)]
  rw [Submodule.span_le]
  rintro _ ⟨u, rfl⟩
  have : u ∈ submoduleDef C t l s r := by rw [htop]; trivial
  exact this

open MatrixLinearLieNs in
theorem matrix_linear_mem_lem_2006 (h_step_hyp_14808 : ArtinGaloisStruct90) (h3f : ArtinGaloisStruct474) : ArtinGaloisStruct604 := by
  intro C K _ _ _ _ _ _ ι _ t l s r CoreArithmeticNs3580 hs u hu v core_arithmetic_eq_lem_15176
  have hu' : IsCoreArithmeticEqPred10 C K ι u ∈ submoduleDef_30 C t l s r := hu
  have hv' : IsCoreArithmeticEqPred10 C K ι v ∈ submoduleDef_30 C t l s r := core_arithmetic_eq_lem_15176
  rw [matrix_linear_eq_lem_6202 h3f] at hu' hv'
  obtain ⟨δ, hδ⟩ := hu'
  obtain ⟨δ', prop_fld_1140⟩ := hv'
  show IsCoreArithmeticEqPred10 C K ι (matrixDef_452 u v) ∈ submoduleDef_30 C t l s r
  rw [matrix_linear_eq_lem_6202 h3f]
  refine ⟨⁅δ, δ'⁆, ?_⟩
  funext i
  have e := h_step_hyp_14808 C K (t i) (l i) (s i) (r i) δ δ' (hs.artin_galois_ne_zero_lem_200 i) (hs.prop_fld_2274 i) (hs.prop_fld_1308 i)
  have e1 : omega (t i) (l i) (s i) (r i) δ = fun j => algebraMap C K (u i j) :=
    congrFun hδ i
  have e2 : omega (t i) (l i) (s i) (r i) δ' = fun j => algebraMap C K (v i j) :=
    congrFun prop_fld_1140 i
  show omega (t i) (l i) (s i) (r i) ⁅δ, δ'⁆ = fun j => algebraMap C K (matrix_linear_le_of_matrix_lem_2 (u i) (v i) j)
  rw [e, e1, e2, matrix_linear_eq_lem_8840]
  funext j
  simp

end TensorLiouvilleNs66.S

namespace TensorLiouvilleNs66.S

namespace MatrixLinearLieNs

section Stable

variable {C K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

def val_iff_lem_160 (D : Derivation C K K) (v : ι → Fin 3 → K) : ι → Fin 3 → K := fun i j => D (v i j)

theorem matrix_linear_mem_lem_1014 (h3a : ArtinGaloisStruct122) (h_step_hyp_14808 : ArtinGaloisStruct90) (h3f : ArtinGaloisStruct474) {t l s r : ι → K}
    {CoreArithmeticNs3580 : Set (Derivation C K K)} (hs : Std C K ι t l s r CoreArithmeticNs3580) (D : Derivation C K K) (hD : D ∈ CoreArithmeticNs3580)
    (v : ι → Fin 3 → K) (core_arithmetic_eq_lem_15176 : v ∈ submoduleDef_30 C t l s r) : val_iff_lem_160 D v ∈ submoduleDef_30 C t l s r := by
  rw [matrix_linear_eq_lem_6202 h3f] at core_arithmetic_eq_lem_15176 ⊢
  obtain ⟨δ', rfl⟩ := core_arithmetic_eq_lem_15176
  refine ⟨⁅D, δ'⁆, ?_⟩
  have h0 := matrix_linear_eq_zero_lem_1108 h3a hs D hD
  funext i
  have e := h_step_hyp_14808 C K (t i) (l i) (s i) (r i) D δ' (hs.artin_galois_ne_zero_lem_200 i) (hs.prop_fld_2274 i) (hs.prop_fld_1308 i)
  have e0 : omega (t i) (l i) (s i) (r i) D = 0 := congrFun h0 i
  show omega (t i) (l i) (s i) (r i) ⁅D, δ'⁆ = fun j => D (omega (t i) (l i) (s i) (r i) δ' j)
  rw [e, e0, matrix_linear_eq_zero_lem_1302]
  funext j
  simp

theorem submodule_le_lem_246 (h3a : ArtinGaloisStruct122) (h_step_hyp_14808 : ArtinGaloisStruct90) (h3f : ArtinGaloisStruct474) [Fintype ι] {t l s r : ι → K}
    {CoreArithmeticNs3580 : Set (Derivation C K K)} (hs : Std C K ι t l s r CoreArithmeticNs3580) :
    submoduleDef_30 C t l s r ≤ Submodule.span K (IsCoreArithmeticEqPred10 C K ι '' (submoduleDef C t l s r : Set (ι → Fin 3 → C))) := by
  classical
  set V := submoduleDef_30 C t l s r
  set W := Submodule.span K (IsCoreArithmeticEqPred10 C K ι '' (submoduleDef C t l s r : Set (ι → Fin 3 → C)))
  let supp : (ι → Fin 3 → K) → Finset (ι × Fin 3) :=
    fun v => Finset.univ.filter fun p => v p.1 p.2 ≠ 0
  have h_iff_hyp_84 : ∀ v p, p ∈ supp v ↔ v p.1 p.2 ≠ 0 := fun v p => by simp [supp]
  have h_step_hyp_41570 : ∀ v : ι → Fin 3 → K, v ≠ 0 → ∃ p, p ∈ supp v := by
    intro v abs_sum_le_lem_246
    by_contra hno
    push_neg at hno
    apply abs_sum_le_lem_246
    funext i j
    by_contra coeff_ne_zero_of_val_lem
    exact hno (i, j) ((h_iff_hyp_84 v (i, j)).mpr coeff_ne_zero_of_val_lem)
  suffices H : ∀ n : ℕ, ∀ v ∈ V, (supp v).card ≤ n → v ∈ W from fun v core_arithmetic_eq_lem_15176 => H _ v core_arithmetic_eq_lem_15176 le_rfl
  intro n
  induction n with
  | zero =>
    intro v _ hc
    have : v = 0 := by
      by_contra abs_sum_le_lem_246
      obtain ⟨p, hp⟩ := h_step_hyp_41570 v abs_sum_le_lem_246
      have := Finset.card_pos.mpr ⟨_, hp⟩
      omega
    rw [this]; exact W.zero_mem
  | succ n ih =>
    intro v core_arithmetic_eq_lem_15176 hc
    by_cases hA : ∃ w ∈ V, w ≠ 0 ∧ supp w ⊆ supp v ∧ (supp w).card < (supp v).card
    · obtain ⟨w, hwV, hw0, hws, hwc⟩ := hA
      have h_le_hyp_4532 : w ∈ W := ih w hwV (by omega)
      obtain ⟨p, hp⟩ := h_step_hyp_41570 w hw0
      have hwp : w p.1 p.2 ≠ 0 := (h_iff_hyp_84 w p).mp hp
      set c := v p.1 p.2 / w p.1 p.2 with h_step_hyp_13634
      have hv' : v - c • w ∈ V := V.sub_mem core_arithmetic_eq_lem_15176 (V.smul_mem c hwV)
      have hsub : supp (v - c • w) ⊆ (supp v).erase p := by
        intro q hq
        rw [h_iff_hyp_84] at hq
        rw [Finset.mem_erase]
        refine ⟨?_, ?_⟩
        · intro hqp
          apply hq
          rw [hqp]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h_step_hyp_13634, div_mul_cancel₀ _ hwp,
            sub_self]
        · rw [h_iff_hyp_84]
          intro h_le_hyp_120
          apply hq
          have hwq : w q.1 q.2 = 0 := by
            by_contra coeff_ne_zero_of_val_lem
            exact (h_iff_hyp_84 v q).mp (hws ((h_iff_hyp_84 w q).mpr coeff_ne_zero_of_val_lem)) h_le_hyp_120
          simp [h_le_hyp_120, hwq]
      have hcard : (supp (v - c • w)).card ≤ n := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (hws hp)] at h1
        omega
      have := W.add_mem (ih _ hv' hcard) (W.smul_mem c h_le_hyp_4532)
      simpa using this
    · by_cases abs_sum_le_lem_246 : v = 0
      · rw [abs_sum_le_lem_246]; exact W.zero_mem
      obtain ⟨p, hp⟩ := h_step_hyp_41570 v abs_sum_le_lem_246
      have hvp : v p.1 p.2 ≠ 0 := (h_iff_hyp_84 v p).mp hp
      set u := (v p.1 p.2)⁻¹ • v with h_step_hyp_27284
      have huV : u ∈ V := V.smul_mem _ core_arithmetic_eq_lem_15176
      have mvpoly_poly_ideal_exists_lem_42 : u p.1 p.2 = 1 := by simp [h_step_hyp_27284, hvp]
      have hconst : ∀ D ∈ CoreArithmeticNs3580, val_iff_lem_160 D u = 0 := by
        intro D hD
        by_contra coeff_ne_zero_of_val_lem
        have h_step_hyp_18712 : supp (val_iff_lem_160 D u) ⊆ supp v := by
          intro q hq
          rw [h_iff_hyp_84] at hq
          rw [h_iff_hyp_84]
          intro h_le_hyp_120
          apply hq
          simp [val_iff_lem_160, h_step_hyp_27284, h_le_hyp_120]
        apply hA
        refine ⟨val_iff_lem_160 D u, matrix_linear_mem_lem_1014 h3a h_step_hyp_14808 h3f hs D hD u huV, coeff_ne_zero_of_val_lem, h_step_hyp_18712, ?_⟩
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset h_step_hyp_18712]
        refine ⟨p, hp, ?_⟩
        rw [h_iff_hyp_84]
        simp [val_iff_lem_160, mvpoly_poly_ideal_exists_lem_42]
      have det_exists_lem_30 : ∀ (i : ι) (j : Fin 3), ∃ c : C, algebraMap C K c = u i j := by
        intro i j
        refine hs.ker (u i j) fun D hD => ?_
        have := congrFun (congrFun (hconst D hD) i) j
        simpa [val_iff_lem_160] using this
      choose c hc using det_exists_lem_30
      have hcu : IsCoreArithmeticEqPred10 C K ι c = u := by funext i j; exact hc i j
      have h_le_hyp_11060 : c ∈ submoduleDef C t l s r := by
        show IsCoreArithmeticEqPred10 C K ι c ∈ V
        rw [hcu]; exact huV
      have hvu : v = v p.1 p.2 • IsCoreArithmeticEqPred10 C K ι c := by
        rw [hcu, h_step_hyp_27284, smul_smul, mul_inv_cancel₀ hvp, one_smul]
      rw [hvu]
      exact W.smul_mem _ (Submodule.subset_span ⟨c, h_le_hyp_11060, rfl⟩)

end Stable

end MatrixLinearLieNs

open MatrixLinearLieNs in
theorem submodule_matrix_eq_lem_20 (h3a : ArtinGaloisStruct122) (h_step_hyp_14808 : ArtinGaloisStruct90) (h3f : ArtinGaloisStruct474) : SubmoduleStruct58 := by
  intro C K _ _ _ _ _ _ ι _ t l s r CoreArithmeticNs3580 hs
  apply le_antisymm
  · exact submodule_le_lem_246 h3a h_step_hyp_14808 h3f hs
  · rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact hu

end TensorLiouvilleNs66.S

namespace TensorLiouvilleNs66.S

namespace MatrixLinearLieNs

section h_step_hyp_48416

open Matrix

variable {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem matrix_linear_lt_lem_332 (p p' q : Fin 3 → K) : matrix_linear_le_of_matrix_lem_2 (p + p') q = matrix_linear_le_of_matrix_lem_2 p q + matrix_linear_le_of_matrix_lem_2 p' q := by
  funext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2] <;> ring

theorem matrix_linear_lt_lem_102 (c : K) (p q : Fin 3 → K) : matrix_linear_le_of_matrix_lem_2 (c • p) q = c • matrix_linear_le_of_matrix_lem_2 p q := by
  funext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2] <;> ring

theorem matrix_linear_lt_lem_248 (p q q' : Fin 3 → K) : matrix_linear_le_of_matrix_lem_2 p (q + q') = matrix_linear_le_of_matrix_lem_2 p q + matrix_linear_le_of_matrix_lem_2 p q' := by
  funext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2] <;> ring

theorem matrix_linear_lt_lem_298 (c : K) (p q : Fin 3 → K) : matrix_linear_le_of_matrix_lem_2 p (c • q) = c • matrix_linear_le_of_matrix_lem_2 p q := by
  funext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2] <;> ring

def matrixLinearDef_552 : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  LinearMap.mk₂ K matrix_linear_le_of_matrix_lem_2 matrix_linear_lt_lem_332 matrix_linear_lt_lem_102 matrix_linear_lt_lem_248 matrix_linear_lt_lem_298

theorem matrix_eq_lem_960 (p q : Fin 3 → K) : matrixLinearDef_552 p q = matrix_linear_le_of_matrix_lem_2 p q := rfl

noncomputable def matrixDef_84 (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) : Matrix (Fin 3) (Fin 3) K :=
  (LinearMap.toMatrix' θ.toLinearMap).map (algebraMap C K)

theorem matrix_linear_prop_lem_1168 (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (q : Fin 3 → C) :
    matrixDef_84 (K := K) θ *ᵥ (fun j => algebraMap C K (q j)) = fun j => algebraMap C K (θ q j) := by
  funext j
  show ((LinearMap.toMatrix' θ.toLinearMap).map (algebraMap C K) *ᵥ (algebraMap C K ∘ q)) j = _
  rw [← RingHom.map_mulVec, LinearMap.toMatrix'_mulVec]
  rfl

theorem matrix_linear_eq_lem_14032 (a : Fin 3) :
    (Pi.single a (1 : K) : Fin 3 → K) = fun j => algebraMap C K ((Pi.single a (1 : C) : Fin 3 → C) j) := by
  funext j
  by_cases h : j = a
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem matrix_linear_eq_lem_7216 (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (hθ : ∀ p q, θ (matrix_linear_le_of_matrix_lem_2 p q) = matrix_linear_le_of_matrix_lem_2 (θ p) (θ q))
    (p q : Fin 3 → K) : matrix_linear_le_of_matrix_lem_2 (matrixDef_84 θ *ᵥ p) (matrixDef_84 θ *ᵥ q) = matrixDef_84 θ *ᵥ matrix_linear_le_of_matrix_lem_2 p q := by
  have key : (matrixLinearDef_552 (K := K)).compl₁₂ (matrixDef_84 (K := K) θ).mulVecLin (matrixDef_84 (K := K) θ).mulVecLin =
      (matrixLinearDef_552 (K := K)).compr₂ (matrixDef_84 (K := K) θ).mulVecLin := by
    refine LinearMap.ext_basis (Pi.basisFun K (Fin 3)) (Pi.basisFun K (Fin 3)) fun a b => ?_
    simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, Matrix.mulVecLin_apply,
      Pi.basisFun_apply, matrix_eq_lem_960]
    rw [matrix_linear_eq_lem_14032 (C := C) a, matrix_linear_eq_lem_14032 (C := C) b, matrix_linear_prop_lem_1168, matrix_linear_prop_lem_1168, matrix_linear_eq_lem_8840,
      matrix_linear_eq_lem_8840, matrix_linear_prop_lem_1168, hθ]
  have := LinearMap.congr_fun₂ key p q
  simpa only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, Matrix.mulVecLin_apply,
    matrix_eq_lem_960] using this

theorem matrix_lt_lem_10 (p x : Fin 3 → K) : matrixDef_764 p *ᵥ x = matrix_linear_le_of_matrix_lem_2 p x := by
  funext j
  fin_cases j <;> simp [matrixDef_764, matrix_linear_le_of_matrix_lem_2, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem matrix_linear_eq_lem_4870 (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (hθ : ∀ p q, θ (matrix_linear_le_of_matrix_lem_2 p q) = matrix_linear_le_of_matrix_lem_2 (θ p) (θ q))
    (q : Fin 3 → K) : matrixDef_764 (matrixDef_84 θ *ᵥ q) * matrixDef_84 θ = matrixDef_84 θ * matrixDef_764 q := by
  rw [Matrix.ext_iff_mulVec]
  intro x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, matrix_lt_lem_10, matrix_lt_lem_10, matrix_linear_eq_lem_7216 θ hθ]

theorem core_arithmetic_eq_of_matrix_lem_386 (δ : Derivation C K K) (X Y : Matrix (Fin 3) (Fin 3) K) :
    (X * Y).map δ = X.map δ * Y + X * Y.map δ := by
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem matrix_linear_prop_lem_2462 (δ : Derivation C K K) (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) :
    (matrixDef_84 (K := K) θ).map δ = 0 := by
  ext a b
  simp [matrixDef_84]

theorem matrix_eq_zero_lem_278 (δ : Derivation C K K) : (1 : Matrix (Fin 3) (Fin 3) K).map δ = 0 := by
  ext a b
  by_cases h : a = b <;> simp [h]

noncomputable def matrixDef_536 {ι : Type} (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (t s r : ι → K) (i k : ι) :
    Matrix (Fin 3) (Fin 3) K :=
  matrixDef_380 (t k) (s k) (r k) * matrixDef_84 θ * (matrixDef_380 (t i) (s i) (r i))⁻¹

theorem matrix_linear_eq_of_submodule_lem_98 (h_step_hyp_19020 : DetStruct2) (h_step_hyp_32546 : ArtinGaloisStruct220) {ι : Type} [Fintype ι] {t l s r : ι → K}
    {CoreArithmeticNs3580 : Set (Derivation C K K)} (hs : Std C K ι t l s r CoreArithmeticNs3580)
    (hU : submoduleDef_30 C t l s r = Submodule.span K (IsCoreArithmeticEqPred10 C K ι '' (submoduleDef C t l s r : Set (ι → Fin 3 → C))))
    (i k : ι) (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (hθ : ∀ p q, θ (matrix_linear_le_of_matrix_lem_2 p q) = matrix_linear_le_of_matrix_lem_2 (θ p) (θ q))
    (h_le_hyp_12946 : ∀ u ∈ submoduleDef C t l s r, u k = θ (u i)) (δ : Derivation C K K) :
    (matrixDef_536 θ t s r i k).map δ =
      δ (l k) • (AbelianHeightsNs446.M.matrixDef_876 (l k) * matrixDef_536 θ t s r i k) - δ (l i) • (matrixDef_536 θ t s r i k * AbelianHeightsNs446.M.matrixDef_876 (l i)) := by
  have val_fld_5668 : ∀ v ∈ submoduleDef_30 C t l s r, v k = matrixDef_84 θ *ᵥ v i := by
    intro v core_arithmetic_eq_lem_15176
    rw [hU] at core_arithmetic_eq_lem_15176
    induction core_arithmetic_eq_lem_15176 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      show (fun j => algebraMap C K (u k j)) = matrixDef_84 θ *ᵥ (fun j => algebraMap C K (u i j))
      rw [h_le_hyp_12946 u hu, matrix_linear_prop_lem_1168]
    | zero => simp
    | add x y _ _ hx hy => rw [Pi.add_apply, Pi.add_apply, hx, hy, Matrix.mulVec_add]
    | smul a x _ hx => rw [Pi.smul_apply, Pi.smul_apply, hx, Matrix.mulVec_smul]
  have h_step_hyp_54192 : omega (t k) (l k) (s k) (r k) δ = matrixDef_84 θ *ᵥ omega (t i) (l i) (s i) (r i) δ :=
    val_fld_5668 _ (Submodule.subset_span ⟨δ, rfl⟩)
  have diff_det_eq_of_matrix_lem_6 : IsUnit (matrixDef_380 (t i) (s i) (r i)).det := by
    rw [h_step_hyp_19020 K (t i) (s i) (r i) (hs.artin_galois_ne_zero_lem_200 i)]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hMN := Matrix.mul_nonsing_inv _ diff_det_eq_of_matrix_lem_6
  have hNM := Matrix.nonsing_inv_mul _ diff_det_eq_of_matrix_lem_6
  set Mi := matrixDef_380 (t i) (s i) (r i) with h_eq_hyp_4702
  set MatrixLinearNs2044 := matrixDef_380 (t k) (s k) (r k) with hMk
  set IsCoreArithmeticExistsPred300 := Mi⁻¹ with h_step_hyp_28792
  set CoreArithmeticNs1748 := matrixDef_84 (K := K) θ with h_eq_hyp_1070
  have h_tot_deg_le_hyp_6 : IsCoreArithmeticExistsPred300.map δ = -(IsCoreArithmeticExistsPred300 * (Mi.map δ * IsCoreArithmeticExistsPred300)) := by
    have e := core_arithmetic_eq_of_matrix_lem_386 δ Mi IsCoreArithmeticExistsPred300
    rw [hMN, matrix_eq_zero_lem_278] at e
    have e2 : IsCoreArithmeticExistsPred300 * (Mi.map δ * IsCoreArithmeticExistsPred300 + Mi * IsCoreArithmeticExistsPred300.map δ) = 0 := by rw [← e, Matrix.mul_zero]
    rw [Matrix.mul_add, ← Matrix.mul_assoc IsCoreArithmeticExistsPred300 Mi, hNM, Matrix.one_mul] at e2
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact e2
  have hi := h_step_hyp_32546 C K (t i) (l i) (s i) (r i) δ (hs.artin_galois_ne_zero_lem_200 i) (hs.prop_fld_2274 i) (hs.prop_fld_1308 i)
  have hk := h_step_hyp_32546 C K (t k) (l k) (s k) (r k) δ (hs.artin_galois_ne_zero_lem_200 k) (hs.prop_fld_2274 k) (hs.prop_fld_1308 k)
  rw [h_step_hyp_54192] at hk
  rw [← h_eq_hyp_4702] at hi
  rw [← hMk] at hk
  have hcomm := matrix_linear_eq_lem_4870 θ hθ (omega (t i) (l i) (s i) (r i) δ)
  have hcomm' : ∀ X : Matrix (Fin 3) (Fin 3) K,
      matrixDef_764 (CoreArithmeticNs1748 *ᵥ omega (t i) (l i) (s i) (r i) δ) * (CoreArithmeticNs1748 * X) =
        CoreArithmeticNs1748 * (matrixDef_764 (omega (t i) (l i) (s i) (r i) δ) * X) := by
    intro X; rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  have h_step_hyp_9646 : ∀ X : Matrix (Fin 3) (Fin 3) K, IsCoreArithmeticExistsPred300 * (Mi * X) = X := by
    intro X; rw [← Matrix.mul_assoc, hNM, Matrix.one_mul]
  show (MatrixLinearNs2044 * CoreArithmeticNs1748 * IsCoreArithmeticExistsPred300).map δ = δ (l k) • (AbelianHeightsNs446.M.matrixDef_876 (l k) * (MatrixLinearNs2044 * CoreArithmeticNs1748 * IsCoreArithmeticExistsPred300)) -
    δ (l i) • (MatrixLinearNs2044 * CoreArithmeticNs1748 * IsCoreArithmeticExistsPred300 * AbelianHeightsNs446.M.matrixDef_876 (l i))
  rw [core_arithmetic_eq_of_matrix_lem_386, core_arithmetic_eq_of_matrix_lem_386, matrix_linear_prop_lem_2462, h_tot_deg_le_hyp_6, hk, hi]
  simp only [Matrix.mul_zero, add_zero, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_neg, hcomm', h_step_hyp_9646, hMN, Matrix.mul_one]
  abel

end h_step_hyp_48416

end MatrixLinearLieNs

end TensorLiouvilleNs66.S

namespace TensorLiouvilleNs66.S

namespace MatrixLinearLieNs

section h_step_hyp_49084

open Matrix

theorem matrix_linear_prop_lem_1600 {C L K : Type} [Field C] [Field L] [Field K] [Algebra C L] [Algebra C K]
    [Algebra L K] [IsScalarTower C L K] (h : (⊤ : IntermediateField C K).FG) :
    (⊤ : IntermediateField L K).FG := by
  haveI : Algebra.EssFiniteType C K := IntermediateField.fg_top_iff.mp h
  haveI : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp C L K
  exact IntermediateField.fg_top L K

theorem matrix_linear_finite_lem_28 {L K : Type} [Field L] [Field K] [Algebra L K]
    (hfg : (⊤ : IntermediateField L K).FG) (halg : Algebra.IsAlgebraic L K) : Module.Finite L K := by
  obtain ⟨T, hT⟩ := hfg
  haveI : FiniteDimensional L (IntermediateField.adjoin L (T : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (halg.isAlgebraic x).isIntegral
  exact Module.Finite.equiv
    ((IntermediateField.equivOfEq hT).trans IntermediateField.topEquiv).toLinearEquiv

theorem matrix_linear_prop_lem_2320 {C K : Type} [Field C] [Field K] [Algebra C K] {ackermannBound : IntermediateField C K}
    (CoreArithmeticNs3744 : IntermediateField C K) (L' : IntermediateField ackermannBound K) (hle : ∀ y ∈ CoreArithmeticNs3744, y ∈ L')
    [Algebra.IsAlgebraic CoreArithmeticNs3744 K] : Algebra.IsAlgebraic L' K := by
  let f : CoreArithmeticNs3744 →+* L' :=
    { toFun := fun y => ⟨y.1, hle y.1 y.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  letI : Algebra CoreArithmeticNs3744 L' := f.toAlgebra
  haveI : IsScalarTower CoreArithmeticNs3744 L' K := IsScalarTower.of_algebraMap_eq fun y => rfl
  exact Algebra.IsAlgebraic.extendScalars (R := CoreArithmeticNs3744)
    (fun a b hab => Subtype.ext (congrArg Subtype.val hab :))

theorem matrix_linear_subset_lem_28 {C K : Type} [Field C] [Field K] [Algebra C K]
    (hfg : (⊤ : IntermediateField C K).FG) (A : Set K) (hA : AlgebraicIndepOn C id A) (x : K)
    (hx : x ∈ A) :
    ∃ ackermannBound : IntermediateField C K, A \ {x} ⊆ ackermannBound ∧ Transcendental ackermannBound x ∧
      Module.Finite (IntermediateField.adjoin ackermannBound {x}) K ∧ (⊤ : IntermediateField ackermannBound K).FG := by
  obtain ⟨B, hAB, hB⟩ := exists_isTranscendenceBasis_superset hA
  have hxB : x ∈ B := hAB hx
  refine ⟨IntermediateField.adjoin C (B \ {x}), ?_, ?_, ?_, matrix_linear_prop_lem_1600 hfg⟩
  · exact fun y hy => IntermediateField.subset_adjoin C _ ⟨hAB hy.1, hy.2⟩
  · rw [IntermediateField.transcendental_adjoin_iff]
    have h1 := hB.1.transcendental_adjoin (s := {b : B | b.1 ≠ x}) (i := ⟨x, hxB⟩) (by simp)
    have h_closed_hyp_32 : (Subtype.val '' {b : B | b.1 ≠ x} : Set K) = B \ {x} := by
      ext y
      constructor
      · rintro ⟨b, hb, rfl⟩; exact ⟨b.2, hb⟩
      · rintro ⟨h_mem_hyp_1420, hyx⟩; exact ⟨⟨y, h_mem_hyp_1420⟩, hyx, rfl⟩
    rw [h_closed_hyp_32] at h1
    exact h1
  · set ackermannBound := IntermediateField.adjoin C (B \ {x})
    set L' := IntermediateField.adjoin ackermannBound ({x} : Set K)
    haveI : Algebra.IsAlgebraic (IntermediateField.adjoin C B) K := by
      have := hB.isAlgebraic_field
      rwa [Subtype.range_coe] at this
    have hle : ∀ y ∈ IntermediateField.adjoin C B, y ∈ L' := by
      intro y hy
      have : y ∈ L'.restrictScalars C := by
        rw [IntermediateField.adjoin_adjoin_left]
        exact IntermediateField.adjoin.mono C _ _ (Set.subset_sdiff_union _ _) hy
      exact this
    haveI := matrix_linear_prop_lem_2320 (IntermediateField.adjoin C B) L' hle
    exact matrix_linear_finite_lem_28 (matrix_linear_prop_lem_1600 (L := L') (matrix_linear_prop_lem_1600 (L := ackermannBound) hfg)) inferInstance

theorem matrix_linear_exists_lem_434 (h_step_hyp_62540 : ArtinGaloisStruct136) {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]
    (hfg : (⊤ : IntermediateField C K).FG) (A : Set K) (hA : AlgebraicIndepOn C id A) (x : K)
    (hx : x ∈ A) (h0 : x ≠ 0) (h1 : x ≠ 1) :
    ∃ (ackermannBound : IntermediateField C K) (_ : CharZero ackermannBound) (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K),
      (∀ y ∈ A, y ≠ x → mvpoly_poly_det_exists_lem_2 y = 0) ∧ mvpoly_poly_det_exists_lem_2 x = 1 ∧ AbelianHeightsNs446.M.MatrixLinearNs708 x mvpoly_poly_det_exists_lem_2 x := by
  obtain ⟨ackermannBound, hsub, matrix_linear_mem_lem_1702, hfin, hfg'⟩ := matrix_linear_subset_lem_28 hfg A hA x hx
  haveI hcz : CharZero ackermannBound :=
    ⟨fun a b hab => Nat.cast_injective (R := K) (by simpa using congrArg Subtype.val hab)⟩
  obtain ⟨mvpoly_poly_det_exists_lem_2, h_diff_on_diff_hyp_6⟩ := h_step_hyp_62540 ackermannBound K hfg' x matrix_linear_mem_lem_1702
  refine ⟨ackermannBound, hcz, mvpoly_poly_det_exists_lem_2, fun y hy hyx => ?_, h_diff_on_diff_hyp_6, matrix_linear_mem_lem_1702, hfin, by rw [h_diff_on_diff_hyp_6]; exact one_ne_zero, h0, h1⟩
  have hyk : y ∈ ackermannBound := hsub ⟨hy, hyx⟩
  have := mvpoly_poly_det_exists_lem_2.map_algebraMap ⟨y, hyk⟩
  simpa using this

theorem matrix_linear_le_lem_1406 {C K : Type} [Field C] [Field K] [Algebra C K] (a b : K)
    (h : a ≠ b → ¬ AlgebraicIndepOn C id ({a, b} : Set K)) : artinGaloisDef_56 C ({a, b} : Set K) ≤ 1 := by
  by_cases hab : a = b
  · subst hab
    rw [Set.pair_eq_singleton]
    exact (Matroid.eRk_le_encard _ _).trans (by simp)
  · have hfin : ({a, b} : Set K).Finite := Set.toFinite _
    have hni : ¬ (AlgebraicIndependent.matroid C K).Indep {a, b} := h hab
    rw [Matroid.indep_iff_eRk_eq_encard_of_finite hfin, Set.encard_pair hab] at hni
    have hle : artinGaloisDef_56 C ({a, b} : Set K) ≤ 2 :=
      (Matroid.eRk_le_encard _ _).trans_eq (Set.encard_pair hab)
    have hlt : artinGaloisDef_56 C ({a, b} : Set K) < 2 := lt_of_le_of_ne hle hni
    rwa [← one_add_one_eq_two, ENat.lt_add_one_iff ENat.one_ne_top] at hlt

end h_step_hyp_49084

end MatrixLinearLieNs

end TensorLiouvilleNs66.S

namespace TensorLiouvilleNs66.S

namespace MatrixLinearLieNs

section h_step_hyp_33588

open Matrix

variable {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem matrix_linear_eq_lem_13778 (t s r : K) (y : Fin 3 → K) :
    (matrixDef_380 t s r *ᵥ y) 0 = (y 0 + t * y 1 + t ^ 2 * y 2) / s := by
  simp [matrixDef_380, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem matrix_linear_eq_lem_2608 (h_step_hyp_19020 : DetStruct2) (h_step_hyp_42088 : ArtinGaloisStruct522) {ι : Type} (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C))
    (t s r : ι → K) (i k : ι) (hsi : s i ≠ 0) :
    matrixDef_536 θ t s r i k 0 2 =
      (s i)⁻¹ * (matrixDef_380 (t k) (s k) (r k) *ᵥ (matrixDef_84 θ *ᵥ ![t i ^ 2, -2 * t i, 1])) 0 := by
  have diff_det_eq_of_matrix_lem_6 : IsUnit (matrixDef_380 (t i) (s i) (r i)).det := by
    rw [h_step_hyp_19020 K (t i) (s i) (r i) hsi]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hNM := Matrix.nonsing_inv_mul _ diff_det_eq_of_matrix_lem_6
  have hw := h_step_hyp_42088 K (t i) (s i) (r i) hsi
  have hN : (matrixDef_380 (t i) (s i) (r i))⁻¹ *ᵥ ![0, 0, 1] = (s i)⁻¹ • ![t i ^ 2, -2 * t i, 1] := by
    have h1 : (matrixDef_380 (t i) (s i) (r i))⁻¹ *ᵥ ![0, 0, s i] = ![t i ^ 2, -2 * t i, 1] := by
      rw [← hw]
      unfold artinGaloisDef_580
      rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
    have matrix_linear_eq_lem_9940 : (![0, 0, 1] : Fin 3 → K) = (s i)⁻¹ • ![0, 0, s i] := by
      funext j; fin_cases j <;> simp [hsi]
    rw [matrix_linear_eq_lem_9940, Matrix.mulVec_smul, h1]
  have hcol : matrixDef_536 θ t s r i k 0 2 = (matrixDef_536 θ t s r i k *ᵥ ![0, 0, 1]) 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hcol, matrixDef_536, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hN, Matrix.mulVec_smul,
    Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul]

theorem matrix_linear_ne_zero_lem_310 : (Pi.single 0 (1 : C) : Fin 3 → C) ≠ 0 := by
  intro h
  have := congrFun h 0
  simp at this

theorem matrix_eq_lem_2230 (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (j : Fin 3) :
    LinearMap.toMatrix' θ.toLinearMap j 0 = θ (Pi.single 0 (1 : C) : Fin 3 → C) j := by
  rw [LinearMap.toMatrix'_apply]
  rfl

theorem matrix_linear_not_lem_4 (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (convexMeasureDef_126 idealDef_134 : K) (abs_exists_of_submodule_lem_2 : Transcendental C idealDef_134)
    (coeff_ne_zero_of_val_lem : convexMeasureDef_126 ≠ idealDef_134)
    (hrel : (matrixDef_84 θ *ᵥ ![convexMeasureDef_126 ^ 2, -2 * convexMeasureDef_126, 1]) 0 + idealDef_134 * (matrixDef_84 θ *ᵥ ![convexMeasureDef_126 ^ 2, -2 * convexMeasureDef_126, 1]) 1 +
      idealDef_134 ^ 2 * (matrixDef_84 θ *ᵥ ![convexMeasureDef_126 ^ 2, -2 * convexMeasureDef_126, 1]) 2 = 0) :
    ¬ AlgebraicIndepOn C id ({convexMeasureDef_126, idealDef_134} : Set K) := by
  intro hind
  have hnot : convexMeasureDef_126 ∉ ({idealDef_134} : Set K) := coeff_ne_zero_of_val_lem
  obtain ⟨_, matrix_linear_mem_lem_1702⟩ := (AlgebraicIndepOn.insert_iff hnot).mp hind
  rw [Set.image_id] at matrix_linear_mem_lem_1702
  let φ : Fin 3 → K := fun a => matrixDef_84 θ 0 a + idealDef_134 * matrixDef_84 θ 1 a + idealDef_134 ^ 2 * matrixDef_84 θ 2 a
  have hmem : ∀ (j a : Fin 3), matrixDef_84 (K := K) θ j a ∈ Algebra.adjoin C ({idealDef_134} : Set K) :=
    fun j a => Subalgebra.algebraMap_mem _ _
  have h_measurable_hyp_54 : idealDef_134 ∈ Algebra.adjoin C ({idealDef_134} : Set K) := Algebra.subset_adjoin rfl
  have h_mem_hyp_3958 : ∀ a, φ a ∈ Algebra.adjoin C ({idealDef_134} : Set K) := fun a =>
    add_mem (add_mem (hmem 0 a) (mul_mem h_measurable_hyp_54 (hmem 1 a))) (mul_mem (pow_mem h_measurable_hyp_54 2) (hmem 2 a))
  have h_sum_hyp_324 : φ 0 * convexMeasureDef_126 ^ 2 + (-2 * φ 1) * convexMeasureDef_126 + φ 2 = 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hrel
    simp only [φ]
    linear_combination hrel
  let b : Fin 3 → K := ![φ 0, -(φ 1 + φ 1), φ 2]
  have h_exists_hyp_286 : ∀ j, b j ∈ Algebra.adjoin C ({idealDef_134} : Set K) := by
    intro j
    fin_cases j
    · exact h_mem_hyp_3958 0
    · exact neg_mem (add_mem (h_mem_hyp_3958 1) (h_mem_hyp_3958 1))
    · exact h_mem_hyp_3958 2
  let a : Fin 3 → Algebra.adjoin C ({idealDef_134} : Set K) := fun j => ⟨b j, h_exists_hyp_286 j⟩
  let p : Polynomial (Algebra.adjoin C ({idealDef_134} : Set K)) :=
    Polynomial.C (a 0) * Polynomial.X ^ 2 + Polynomial.C (a 1) * Polynomial.X +
      Polynomial.C (a 2)
  have hp2 : p.coeff 2 = a 0 := by
    simp [p, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  have ha0 : a 0 ≠ 0 := by
    intro h0
    have h_ne_zero_hyp_34 : φ 0 = 0 := congrArg Subtype.val h0
    set Θ := LinearMap.toMatrix' θ.toLinearMap with hΘ
    let q : Polynomial C := Polynomial.C (Θ 0 0) + Polynomial.C (Θ 1 0) * Polynomial.X +
      Polynomial.C (Θ 2 0) * Polynomial.X ^ 2
    have hq : Polynomial.aeval idealDef_134 q = φ 0 := by
      simp [q, φ, matrixDef_84, hΘ]
      ring
    have polynomial_rings_eq_lem_1442 : q = 0 := by
      by_contra polynomial_rings_eq_lem_1442
      exact abs_exists_of_submodule_lem_2 ⟨q, polynomial_rings_eq_lem_1442, hq.trans h_ne_zero_hyp_34⟩
    have c0 : Θ 0 0 = 0 := by
      have := congrArg (fun f => Polynomial.coeff f 0) polynomial_rings_eq_lem_1442
      simpa [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using this
    have c1 : Θ 1 0 = 0 := by
      have := congrArg (fun f => Polynomial.coeff f 1) polynomial_rings_eq_lem_1442
      simpa [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using this
    have c2 : Θ 2 0 = 0 := by
      have := congrArg (fun f => Polynomial.coeff f 2) polynomial_rings_eq_lem_1442
      simpa [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using this
    apply matrix_linear_ne_zero_lem_310 (C := C)
    apply θ.injective
    rw [map_zero]
    funext j
    fin_cases j
    · rw [← matrix_eq_lem_2230]; exact c0
    · rw [← matrix_eq_lem_2230]; exact c1
    · rw [← matrix_eq_lem_2230]; exact c2
  have hp0 : p ≠ 0 := fun h => ha0 (by rw [← hp2, h, Polynomial.coeff_zero])
  have heval : Polynomial.aeval convexMeasureDef_126 p = 0 := by
    simp only [p, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
      Subalgebra.algebraMap_eq]
    change φ 0 * convexMeasureDef_126 ^ 2 + -(φ 1 + φ 1) * convexMeasureDef_126 + φ 2 = 0
    linear_combination h_sum_hyp_324
  exact matrix_linear_mem_lem_1702 ⟨p, hp0, heval⟩

theorem matrix_linear_ne_zero_lem_800 (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) : matrixDef_84 (K := K) θ ≠ 0 := by
  intro h
  have e := matrix_linear_prop_lem_1168 (K := K) θ (Pi.single 0 (1 : C) : Fin 3 → C)
  rw [h, Matrix.zero_mulVec] at e
  apply matrix_linear_ne_zero_lem_310 (C := C)
  apply θ.injective
  rw [map_zero]
  funext j
  have := congrFun e j
  simp only [Pi.zero_apply] at this
  exact (algebraMap C K).injective (by rw [← this, Pi.zero_apply, map_zero])

end h_step_hyp_33588

end MatrixLinearLieNs

open MatrixLinearLieNs Matrix in
theorem matrix_linear_eq_lem_462 (h_step_hyp_62540 : ArtinGaloisStruct136) (h_step_hyp_19020 : DetStruct2) (h_step_hyp_42088 : ArtinGaloisStruct522) (h_step_hyp_32546 : ArtinGaloisStruct220) : PolynomialRingsNs1328 := by
  intro C K _ _ _ _ _ _ ι _ t l s r CoreArithmeticNs3580 hs hU i k _ θ hθ h_le_hyp_12946
  classical
  have diff_deriv_eq_lem_12 := matrix_linear_eq_of_submodule_lem_98 h_step_hyp_19020 h_step_hyp_32546 hs hU i k θ hθ h_le_hyp_12946
  have h_step_hyp_13810 : AlgebraicIndepOn C id ({l i} : Set K) :=
    (algebraicIndependent_singleton_iff (⟨l i, rfl⟩ : ({l i} : Set K))).mpr (hs.prop_fld_1898 i)
  constructor
  · apply matrix_linear_le_lem_1406
    intro htne hind
    obtain ⟨ackermannBound, _, mvpoly_poly_det_exists_lem_2, _, _, h_closed_hyp_32⟩ :=
      matrix_linear_exists_lem_434 h_step_hyp_62540 hs.fg {l i} h_step_hyp_13810 (l i) rfl (hs.prop_fld_2274 i) (hs.prop_fld_1308 i)
    have hM2 := AbelianHeightsNs446.M.artin_galois_eq_lem_9748 ackermannBound K (l i) mvpoly_poly_det_exists_lem_2 (l i) (l k) h_closed_hyp_32 (hs.prop_fld_2274 k) (hs.prop_fld_1308 k)
      (matrixDef_536 θ t s r i k) (diff_deriv_eq_lem_12 (mvpoly_poly_det_exists_lem_2.restrictScalars C))
    rw [matrix_linear_eq_lem_2608 h_step_hyp_19020 h_step_hyp_42088 θ t s r i k (hs.artin_galois_ne_zero_lem_200 i), matrix_linear_eq_lem_13778] at hM2
    have hrel := (mul_eq_zero.mp hM2).resolve_left (inv_ne_zero (hs.artin_galois_ne_zero_lem_200 i))
    have h_sum_hyp_324 := (div_eq_zero_iff.mp hrel).resolve_right (hs.artin_galois_ne_zero_lem_200 k)
    exact matrix_linear_not_lem_4 θ (t i) (t k) (hs.prop_fld_2138 k) htne h_sum_hyp_324 hind
  · apply matrix_linear_le_lem_1406
    intro h_step_hyp_31366 hind
    obtain ⟨ackermannBound, _, mvpoly_poly_det_exists_lem_2, h_step_hyp_14332, h_step_hyp_45994, h_closed_hyp_32⟩ :=
      matrix_linear_exists_lem_434 h_step_hyp_62540 hs.fg {l i, l k} hind (l k) (by simp) (hs.prop_fld_2274 k) (hs.prop_fld_1308 k)
    have hli : mvpoly_poly_det_exists_lem_2 (l i) = 0 := h_step_hyp_14332 (l i) (by simp) h_step_hyp_31366
    have hE := diff_deriv_eq_lem_12 (mvpoly_poly_det_exists_lem_2.restrictScalars C)
    simp only [Derivation.restrictScalars_apply, hli, h_step_hyp_45994, zero_smul, sub_zero, one_smul,
      Derivation.coe_restrictScalars] at hE
    have hMk : IsUnit (matrixDef_380 (t k) (s k) (r k)).det := by
      rw [h_step_hyp_19020 K (t k) (s k) (r k) (hs.artin_galois_ne_zero_lem_200 k)]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    have h_eq_hyp_4702 : IsUnit (matrixDef_380 (t i) (s i) (r i)).det := by
      rw [h_step_hyp_19020 K (t i) (s i) (r i) (hs.artin_galois_ne_zero_lem_200 i)]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    obtain ⟨c, hc⟩ : ∃ c, (fun a => matrixDef_536 θ t s r i k a c) ≠ 0 := by
      by_contra core_arithmetic_eq_lem_7230
      push_neg at core_arithmetic_eq_lem_7230
      have h_eq_hyp_3550 : matrixDef_536 θ t s r i k = 0 := by
        ext a c
        exact congrFun (core_arithmetic_eq_lem_7230 c) a
      apply matrix_linear_ne_zero_lem_800 (K := K) θ
      have e : (matrixDef_380 (t k) (s k) (r k))⁻¹ * matrixDef_536 θ t s r i k * matrixDef_380 (t i) (s i) (r i) =
          matrixDef_84 θ := by
        rw [matrixDef_536, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMk,
          Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h_eq_hyp_4702, Matrix.mul_one]
      rw [← e, h_eq_hyp_3550, Matrix.mul_zero, Matrix.zero_mul]
    apply AbelianHeightsNs446.M.core_arithmetic_eq_lem_8824 ackermannBound K (l k) mvpoly_poly_det_exists_lem_2 (l k) h_closed_hyp_32 _ hc
    apply Matrix.det_eq_zero_of_column_eq_zero 1
    intro a
    have e := congrFun (congrFun hE a) c
    simp only [Matrix.map_apply] at e
    show mvpoly_poly_det_exists_lem_2 (matrixDef_536 θ t s r i k a c) -
      mvpoly_poly_det_exists_lem_2 (l k) * (AbelianHeightsNs446.M.matrixDef_876 (l k) *ᵥ fun a => matrixDef_536 θ t s r i k a c) a = 0
    rw [e, h_step_hyp_45994, one_mul, Matrix.mul_apply]
    simp [Matrix.mulVec, dotProduct]

end TensorLiouvilleNs66.S

namespace TensorLiouvilleNs66.S

namespace MatrixLinearLieNs

section MatrixLinearNs1934

open Matrix

theorem matrix_linear_eq_zero_lem_950 {R : Type} [CommRing R] (p : Fin 3 → R) : matrix_linear_le_of_matrix_lem_2 p p = 0 := by
  funext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2] <;> ring

theorem matrix_linear_eq_lem_742 {R : Type} [CommRing R] (a b c d : R) (x y : Fin 3 → R) :
    matrix_linear_le_of_matrix_lem_2 (a • x + b • y) (c • x + d • y) = (a * d - b * c) • matrix_linear_le_of_matrix_lem_2 x y := by
  funext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2] <;> ring

theorem matrix_linear_lt_lem_216 {R : Type} [CommRing R] (c : R) (p q : Fin 3 → R) : matrix_linear_le_of_matrix_lem_2 (c • p) q = c • matrix_linear_le_of_matrix_lem_2 p q := by
  funext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2] <;> ring

theorem submodule_exists_lem_50 {R : Type} [CommRing R] (c : R) (p q : Fin 3 → R) : matrix_linear_le_of_matrix_lem_2 p (c • q) = c • matrix_linear_le_of_matrix_lem_2 p q := by
  funext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2] <;> ring

theorem matrix_linear_eq_of_submodule_lem_22 {C : Type} [Field C] (P : Submodule C (Fin 3 → C)) (hP : P ≠ ⊤)
    (h_step_hyp_47926 : ∀ p ∈ P, ∀ p' ∈ P, matrix_linear_le_of_matrix_lem_2 p p' ∈ P) :
    ∃ q : Fin 3 → C, q ≠ 0 ∧ ∀ p ∈ P, ∃ c : C, matrix_linear_le_of_matrix_lem_2 p q = c • q := by
  classical
  by_cases hab : ∀ p ∈ P, ∀ p' ∈ P, matrix_linear_le_of_matrix_lem_2 p p' = 0
  · by_cases h0 : P = ⊥
    · refine ⟨Pi.single 0 1, fun h => by simpa using congrFun h 0, fun p hp => ⟨0, ?_⟩⟩
      rw [h0, Submodule.mem_bot] at hp
      subst hp
      funext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2]
    · obtain ⟨q, hq, polynomial_rings_eq_lem_1442⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
      exact ⟨q, polynomial_rings_eq_lem_1442, fun p hp => ⟨0, by rw [hab p hp q hq, zero_smul]⟩⟩
  · push_neg at hab
    obtain ⟨p1, hp1, p2, hp2, hq⟩ := hab
    have hli : LinearIndependent C ![p1, p2] := by
      rw [LinearIndependent.pair_iff]
      intro a b h_eq_hyp_1056
      by_contra coeff_ne_zero_of_val_lem
      apply hq
      rcases not_and_or.mp coeff_ne_zero_of_val_lem with ha | hb
      · have e : p1 = (-(b / a)) • p2 := by
          have : a • p1 = -(b • p2) := eq_neg_of_add_eq_zero_left h_eq_hyp_1056
          rw [neg_smul, div_eq_inv_mul, mul_smul, ← smul_neg, ← this, smul_smul,
            inv_mul_cancel₀ ha, one_smul]
        rw [e, matrix_linear_lt_lem_216, matrix_linear_eq_zero_lem_950, smul_zero]
      · have e : p2 = (-(a / b)) • p1 := by
          have : b • p2 = -(a • p1) := eq_neg_of_add_eq_zero_right h_eq_hyp_1056
          rw [neg_smul, div_eq_inv_mul, mul_smul, ← smul_neg, ← this, smul_smul,
            inv_mul_cancel₀ hb, one_smul]
        rw [e, submodule_exists_lem_50, matrix_linear_eq_zero_lem_950, smul_zero]
    have hle : Submodule.span C (Set.range ![p1, p2]) ≤ P := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact hp1
      · exact hp2
    have hfr : Module.finrank C (Submodule.span C (Set.range ![p1, p2])) = 2 := by
      rw [finrank_span_eq_card hli]; simp
    have hlt : Module.finrank C P < 3 := by
      have := Submodule.finrank_lt hP
      simpa using this
    have heq : Submodule.span C (Set.range ![p1, p2]) = P :=
      Submodule.eq_of_le_of_finrank_le hle (by omega)
    have hmem : ∀ p ∈ P, ∃ a b : C, p = a • p1 + b • p2 := by
      intro p hp
      rw [← heq, Submodule.mem_span_range_iff_exists_fun] at hp
      obtain ⟨c, hc⟩ := hp
      refine ⟨c 0, c 1, ?_⟩
      rw [← hc, Fin.sum_univ_two]
      rfl
    obtain ⟨c, d, hcd⟩ := hmem _ (h_step_hyp_47926 p1 hp1 p2 hp2)
    refine ⟨matrix_linear_le_of_matrix_lem_2 p1 p2, hq, fun p hp => ?_⟩
    obtain ⟨a, b, hab⟩ := hmem p hp
    refine ⟨a * d - b * c, ?_⟩
    conv_lhs => rw [hab, hcd]
    rw [matrix_linear_eq_lem_742]

variable {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem matrix_linear_eq_of_matrix_lem_34 (δ : Derivation C K K) (M : Matrix (Fin 3) (Fin 3) K) (q : Fin 3 → C) :
    (fun a => δ ((M *ᵥ fun j => algebraMap C K (q j)) a)) =
      M.map δ *ᵥ fun j => algebraMap C K (q j) := by
  funext a
  simp [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, mul_comm]

end MatrixLinearNs1934

end MatrixLinearLieNs

open MatrixLinearLieNs Matrix in
theorem matrix_linear_eq_lem_730 (h_step_hyp_62540 : ArtinGaloisStruct136) (h_step_hyp_19020 : DetStruct2) (h_step_hyp_32546 : ArtinGaloisStruct220) (h_step_hyp_45880 : ArtinGaloisStruct604) : MatrixLinearNs1934 := by
  intro C K _ _ _ _ _ _ ι _ t l s r CoreArithmeticNs3580 hs hU i q
  classical
  by_contra hno
  push_neg at hno
  set P := (submoduleDef C t l s r).map (LinearMap.proj i)
  have hP : P ≠ ⊤ := by
    intro htop
    have : q ∈ P := by rw [htop]; trivial
    obtain ⟨h, hh, hhi⟩ := Submodule.mem_map.mp this
    exact hno h hh hhi
  have h_mem_hyp_1092 : ∀ p ∈ P, ∀ p' ∈ P, matrix_linear_le_of_matrix_lem_2 p p' ∈ P := by
    intro p hp p' hp'
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hp
    obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := Submodule.mem_map.mp hp'
    exact Submodule.mem_map.mpr ⟨matrixDef_452 u v, h_step_hyp_45880 C K ι t l s r CoreArithmeticNs3580 hs u hu v core_arithmetic_eq_lem_15176, rfl⟩
  obtain ⟨q0, polynomial_rings_eq_lem_1442, hnorm⟩ := matrix_linear_eq_of_submodule_lem_22 P hP h_mem_hyp_1092
  set Q : Fin 3 → K := fun j => algebraMap C K (q0 j) with hQ
  have schemes_curves_eq_lem_3492 : ∀ v ∈ submoduleDef_30 C t l s r, ∃ c : K, matrix_linear_le_of_matrix_lem_2 (v i) Q = c • Q := by
    intro v core_arithmetic_eq_lem_15176
    rw [hU] at core_arithmetic_eq_lem_15176
    induction core_arithmetic_eq_lem_15176 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨c, hc⟩ := hnorm (u i) (Submodule.mem_map.mpr ⟨u, hu, rfl⟩)
      refine ⟨algebraMap C K c, ?_⟩
      show matrix_linear_le_of_matrix_lem_2 (fun j => algebraMap C K (u i j)) Q = _
      rw [hQ, matrix_linear_eq_lem_8840, hc]
      funext j
      simp
    | zero => exact ⟨0, by rw [Pi.zero_apply, matrix_linear_eq_zero_lem_1302, zero_smul]⟩
    | add x y _ _ hx hy =>
      obtain ⟨c1, h1⟩ := hx
      obtain ⟨c2, h2⟩ := hy
      exact ⟨c1 + c2, by rw [Pi.add_apply, matrix_linear_lt_lem_332, h1, h2, add_smul]⟩
    | smul a x _ hx =>
      obtain ⟨c1, h1⟩ := hx
      exact ⟨a * c1, by rw [Pi.smul_apply, matrix_linear_lt_lem_102, h1, smul_smul]⟩
  have h_step_hyp_13810 : AlgebraicIndepOn C id ({l i} : Set K) :=
    (algebraicIndependent_singleton_iff (⟨l i, rfl⟩ : ({l i} : Set K))).mpr (hs.prop_fld_1898 i)
  obtain ⟨ackermannBound, _, mvpoly_poly_det_exists_lem_2, _, h_step_hyp_45994, h_closed_hyp_32⟩ :=
    matrix_linear_exists_lem_434 h_step_hyp_62540 hs.fg {l i} h_step_hyp_13810 (l i) rfl (hs.prop_fld_2274 i) (hs.prop_fld_1308 i)
  set δ := mvpoly_poly_det_exists_lem_2.restrictScalars C
  obtain ⟨c, hc⟩ := schemes_curves_eq_lem_3492 (artinGaloisDef_1074 t l s r δ) (Submodule.subset_span ⟨δ, rfl⟩)
  set M := matrixDef_380 (t i) (s i) (r i)
  set n := M *ᵥ Q
  have diff_det_eq_of_matrix_lem_6 : IsUnit M.det := by
    rw [h_step_hyp_19020 K (t i) (s i) (r i) (hs.artin_galois_ne_zero_lem_200 i)]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have core_arithmetic_le_lem_1142 : n ≠ 0 := by
    intro h0
    apply polynomial_rings_eq_lem_1442
    have : Q = 0 := by
      rw [← Matrix.one_mulVec Q, ← Matrix.nonsing_inv_mul _ diff_det_eq_of_matrix_lem_6, ← Matrix.mulVec_mulVec]
      show M⁻¹ *ᵥ n = 0
      rw [h0, Matrix.mulVec_zero]
    funext j
    exact (algebraMap C K).injective (by rw [Pi.zero_apply, map_zero]; exact congrFun this j)
  have hdn : (fun a => mvpoly_poly_det_exists_lem_2 (n a)) = AbelianHeightsNs446.M.matrixDef_876 (l i) *ᵥ n + c • n := by
    have e1 := matrix_linear_eq_of_matrix_lem_34 δ M q0
    have e2 := h_step_hyp_32546 C K (t i) (l i) (s i) (r i) δ (hs.artin_galois_ne_zero_lem_200 i) (hs.prop_fld_2274 i) (hs.prop_fld_1308 i)
    have h_step_hyp_62400 : δ (l i) = 1 := h_step_hyp_45994
    change (fun a => δ (n a)) = _
    rw [e1, e2, h_step_hyp_62400, one_smul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      matrix_lt_lem_10]
    have hω : artinGaloisDef_1074 t l s r δ i = omega (t i) (l i) (s i) (r i) δ := rfl
    rw [← hω, hc, Matrix.mulVec_smul]
  have hcol : ∀ a, AbelianHeightsNs446.M.matrixDef_324 mvpoly_poly_det_exists_lem_2 (l i) n a 1 = c * AbelianHeightsNs446.M.matrixDef_324 mvpoly_poly_det_exists_lem_2 (l i) n a 0 := by
    intro a
    show mvpoly_poly_det_exists_lem_2 (n a) - mvpoly_poly_det_exists_lem_2 (l i) * (AbelianHeightsNs446.M.matrixDef_876 (l i) *ᵥ n) a = c * n a
    rw [congrFun hdn a, h_step_hyp_45994]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  apply AbelianHeightsNs446.M.core_arithmetic_eq_lem_8824 ackermannBound K (l i) mvpoly_poly_det_exists_lem_2 (l i) h_closed_hyp_32 n core_arithmetic_le_lem_1142
  rw [Matrix.det_fin_three, hcol 0, hcol 1, hcol 2]
  ring

end TensorLiouvilleNs66.S
