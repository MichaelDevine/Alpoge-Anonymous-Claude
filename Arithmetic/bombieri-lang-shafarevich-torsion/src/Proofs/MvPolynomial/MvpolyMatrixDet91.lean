import Mathlib
import Proofs.Convex.ConvexMvpolyMatrix6

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_9078.aux_sym_5475

section Closure

variable {E : Type}

private def AuxNs1609 (Q : (E → ℂ) → Prop) : Prop :=
  (∀ c : ℂ, Q fun _ => c) ∧ (∀ f g, Q f → Q g → Q fun w => f w + g w) ∧
    ∀ f g, Q f → Q g → Q fun w => f w * g w

private theorem AuxNs1609.aux_sym_60 {Q : (E → ℂ) → Prop} (hQ : AuxNs1609 Q) {f g : E → ℂ}
    (hf : Q f) (hg : Q g) : Q fun w => f w - g w := by
  have h := hQ.2.1 _ _ hf (hQ.2.2 _ _ (hQ.1 (-1)) hg)
  simpa [sub_eq_add_neg] using h

private theorem AuxNs1609.aux_sym_39 {Q : (E → ℂ) → Prop} (hQ : AuxNs1609 Q) {ι : Type}
    (s : Finset ι) (f : ι → E → ℂ) (hf : ∀ i, Q (f i)) : Q fun w => ∑ i ∈ s, f i w := by
  have h := Finset.sum_induction (s := s) f Q (fun a b ha hb => hQ.2.1 a b ha hb) (hQ.1 0)
    fun i _ => hf i
  convert h using 1
  funext w
  rw [Finset.sum_apply]

private theorem AuxNs1609.aux_decl_100 {Q : (E → ℂ) → Prop} (hQ : AuxNs1609 Q) {ι : Type}
    (s : Finset ι) (f : ι → E → ℂ) (hf : ∀ i, Q (f i)) : Q fun w => ∏ i ∈ s, f i w := by
  have h := Finset.prod_induction (s := s) f Q (fun a b ha hb => hQ.2.2 a b ha hb) (hQ.1 1)
    fun i _ => hf i
  convert h using 1
  funext w
  rw [Finset.prod_apply]

private theorem AuxNs1609.det {Q : (E → ℂ) → Prop} (hQ : AuxNs1609 Q) {m : Type} [Fintype m]
    [DecidableEq m] (A : E → Matrix m m ℂ) (hA : ∀ i j, Q fun w => A w i j) :
    Q fun w => (A w).det := by
  simp_rw [Matrix.det_apply']
  exact hQ.aux_sym_39 Finset.univ
    (fun (σ : Equiv.Perm m) w => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A w (σ i) i)
    fun σ => hQ.2.2 _ _ (hQ.1 _) (hQ.aux_decl_100 Finset.univ (fun i w => A w (σ i) i) fun i => hA _ _)

private theorem AuxNs1609.aux_decl_64 {Q : (E → ℂ) → Prop} (hQ : AuxNs1609 Q) {m : Type}
    [Fintype m] [DecidableEq m] (A : E → Matrix m m ℂ) (hA : ∀ i j, Q fun w => A w i j)
    (i j : m) : Q fun w => (A w).adjugate i j := by
  simp_rw [Matrix.adjugate_apply]
  refine hQ.det (fun w => (A w).updateRow j (Pi.single i 1)) fun r c => ?_
  by_cases h : r = j
  · subst h
    simpa using hQ.1 ((Pi.single i (1 : ℂ) : m → ℂ) c)
  · simpa [Matrix.updateRow_ne h] using hA r c

private theorem AuxNs1609.aux_lem_300 {Q : (E → ℂ) → Prop} (hQ : AuxNs1609 Q) {m k : Type}
    [Fintype k] (A : E → Matrix m k ℂ) (v : E → k → ℂ) (hA : ∀ i j, Q fun w => A w i j)
    (aux_sym_6589 : ∀ j, Q fun w => v w j) (l : m) : Q fun w => (A w *ᵥ v w) l := by
  simp only [Matrix.mulVec, dotProduct]
  exact hQ.aux_sym_39 Finset.univ (fun j w => A w l j * v w j) fun j => hQ.2.2 _ _ (hA l j) (aux_sym_6589 j)

private theorem matrix_sum_eq_of_linear_map_lem_2 {n ι : Type} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ →ₗ[ℂ] (ι → ℂ)) (X : Matrix n n ℂ) (l : ι) :
    P X l = ∑ p, ∑ q, X p q * P (Matrix.single p q 1) l := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hs : Matrix.single p q (X p q) = X p q • Matrix.single p q (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, Pi.smul_apply, smul_eq_mul]

private theorem AuxNs1609.aux_decl_186 {Q : (E → ℂ) → Prop} (hQ : AuxNs1609 Q) {n ι : Type}
    [Fintype n] [DecidableEq n] (P : Matrix n n ℂ →ₗ[ℂ] (ι → ℂ)) (A : E → Matrix n n ℂ)
    (hA : ∀ i j, Q fun w => A w i j) (l : ι) : Q fun w => P (A w) l := by
  have h_step_55675 : (fun w => P (A w) l) = fun w => ∑ p, ∑ q, A w p q * P (Matrix.single p q 1) l :=
    funext fun w => matrix_sum_eq_of_linear_map_lem_2 P (A w) l
  rw [h_step_55675]
  exact hQ.aux_sym_39 Finset.univ (fun p w => ∑ q, A w p q * P (Matrix.single p q 1) l) fun p =>
    hQ.aux_sym_39 Finset.univ (fun q w => A w p q * P (Matrix.single p q 1) l) fun q =>
      hQ.2.2 _ _ (hA p q) (hQ.1 _)

end Closure

private theorem complex_analytic_of_norm_lem {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : E) : AuxNs1609 fun f : E → ℂ => AnalyticAt ℂ f x :=
  ⟨fun _ => analyticAt_const, fun _ _ hf hg => hf.add hg, fun _ _ hf hg => hf.mul hg⟩

private theorem complex_of_norm_lem_5 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : Set E) : AuxNs1609 fun f : E → ℂ => AnalyticOnNhd ℂ f D :=
  ⟨fun _ => analyticOnNhd_const, fun _ _ hf hg => hf.add hg, fun _ _ hf hg => hf.mul hg⟩

private theorem complex_lem_353 (n0 : aux_sym_3759) {d : Type} (D : Set (d → ℂ)) :
    AuxNs1609 fun f : (d → ℂ) → ℂ => complexDef_202 D f := by
  refine ⟨fun c => ?_, fun f g hf hg => ((n0 _ _ D id).2.2.1 f g hf hg).1,
    fun f g hf hg => ((n0 _ _ D id).2.2.1 f g hf hg).2⟩
  show AuxNs1017 D id fun _ => c
  simpa using (n0 _ _ D id).2.1 (MvPolynomial.C c)

private theorem finset_lem_74 {d V : Type} [Fintype d] [AddCommGroup V]
    [Module ℂ V] (v : ℂ → d → V) (Δ : Set ℂ) (hΔ : Δ.Nonempty) :
    ∃ aux_sym_8753 ∈ Δ, ∃ K : Finset d, LinearIndependent ℂ (fun k : K => v aux_sym_8753 k) ∧
      ∀ u ∈ Δ, ∀ K' : Finset d, LinearIndependent ℂ (fun k : K' => v u k) → K'.card ≤ K.card := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ u ∈ Δ, ∃ K : Finset d, K.card = m ∧ LinearIndependent ℂ (fun k : K => v u k)
  obtain ⟨u0, hu0⟩ := hΔ
  have h0 : P 0 := ⟨u0, hu0, ∅, rfl, linearIndependent_empty_type⟩
  obtain ⟨aux_sym_8753, hu2, K, hK, hind⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (Fintype.card d)) h0
  exact ⟨aux_sym_8753, hu2, K, hind, fun u hu K' hK' =>
    hK ▸ Nat.le_findGreatest (Finset.card_le_univ K') ⟨u, hu, K', rfl, hK'⟩⟩

private theorem submodule_complex_mem_of_lin_indep_lem_2 {d V : Type} [AddCommGroup V] [Module ℂ V] [DecidableEq d]
    (v : d → V) (K : Finset d) (hK : LinearIndependent ℂ fun k : K => v k)
    (hmax : ∀ K' : Finset d, LinearIndependent ℂ (fun k : K' => v k) → K'.card ≤ K.card)
    (i : d) : v i ∈ Submodule.span ℂ (Set.range fun k : K => v k) := by
  by_contra h
  have hi : i ∉ K := fun hi => h (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  have h_step_35346 : LinearIndepOn ℂ v (insert i (K : Set d)) :=
    LinearIndepOn.insert hK (by rwa [Set.image_eq_range])
  rw [← Finset.coe_insert] at h_step_35346
  have hle := hmax (insert i K) h_step_35346
  rw [Finset.card_insert_of_notMem hi] at hle
  omega

theorem aux_lem_28168 : auxDef_6786 := by
  intro _ n0 n1 d n _ _ ω a Δ D h_step_38998 h_step_49418 h_step_47276
  classical
  obtain ⟨aux_sym_8753, hu2, K, h_step_16034, h_step_31612⟩ :=
    finset_lem_74 (fun u j => ω j (a u)) Δ h_step_38998.ne
  have h_step_53128 : a aux_sym_8753 ∈ D := h_step_38998.maps hu2
  let L := Fintype.linearCombination ℂ (fun k : K => ω k (a aux_sym_8753))
  have aux_sym_5181 : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    funext k
    exact Fintype.linearIndependent_iff.1 h_step_16034 c (by simpa [L, Fintype.linearCombination_apply] using hc) k
  obtain ⟨P, hP⟩ := L.exists_leftInverse_of_injective aux_sym_5181
  have h_step_43731 : ∀ k : K, P (ω k (a aux_sym_8753)) = Pi.single k 1 := by
    intro k
    have h1 : L (Pi.single k 1) = ω k (a aux_sym_8753) := by
      simp [L, Fintype.linearCombination_apply_single]
    rw [← h1, ← LinearMap.comp_apply, hP, LinearMap.id_apply]
  obtain ⟨M, hM⟩ : ∃ M : (d → ℂ) → Matrix K K ℂ, ∀ w, M w = Matrix.of fun (l k : K) => P (ω k w) l :=
    ⟨_, fun _ => rfl⟩
  have hM1 : M (a aux_sym_8753) = 1 := by
    ext l k
    rw [hM, Matrix.of_apply, h_step_43731, Pi.single_apply, Matrix.one_apply]
  have h_step_4334 : ∀ w (c : K → ℂ), P (∑ k, c k • ω k w) = M w *ᵥ c := by
    intro w c
    funext l
    simp [hM, Matrix.mulVec, dotProduct, map_sum, Finset.sum_apply, mul_comm]
  have hindep : ∀ w, (M w).det ≠ 0 → LinearIndependent ℂ (fun k : K => ω k w) := by
    intro w aux_sym_6395
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have h_step_22929 : M w *ᵥ c = 0 := by rw [← h_step_4334, hc, map_zero]
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero aux_sym_6395 h_step_22929)
  obtain ⟨δ, hδ⟩ : ∃ δ : d → n → n → (d → ℂ) → ℂ, ∀ i p q w, δ i p q w =
      (M w).det * ω i w p q - ∑ k, ((M w).adjugate *ᵥ P (ω i w)) k * ω k w p q :=
    ⟨_, fun _ _ _ _ => rfl⟩
  have closed : ∀ Q : ((d → ℂ) → ℂ) → Prop, AuxNs1609 Q → (∀ j p q, Q fun w => ω j w p q) →
      Q (fun w => (M w).det) ∧ (∀ i k, Q fun w => ((M w).adjugate *ᵥ P (ω i w)) k) ∧
        ∀ i p q, Q (δ i p q) := by
    intro Q hQ h_step_1308
    have h_step_10497 : ∀ l k, Q fun w => M w l k := by
      intro l k
      simp only [hM, Matrix.of_apply]
      exact hQ.aux_decl_186 P (ω k) (h_step_1308 k) l
    have hadj : ∀ i k, Q fun w => ((M w).adjugate *ᵥ P (ω i w)) k := fun i k =>
      hQ.aux_lem_300 _ _ (hQ.aux_decl_64 M h_step_10497) (fun l => hQ.aux_decl_186 P (ω i) (h_step_1308 i) l) k
    refine ⟨hQ.det M h_step_10497, hadj, fun i p q => ?_⟩
    have h_step_55675 : δ i p q = fun w =>
        (M w).det * ω i w p q - ∑ k, ((M w).adjugate *ᵥ P (ω i w)) k * ω k w p q :=
      funext (hδ i p q)
    rw [h_step_55675]
    exact hQ.aux_sym_60 (hQ.2.2 _ _ (hQ.det M h_step_10497) (h_step_1308 i p q))
      (hQ.aux_sym_39 Finset.univ (fun k w => ((M w).adjugate *ᵥ P (ω i w)) k * ω k w p q) fun k =>
        hQ.2.2 _ _ (hadj i k) (h_step_1308 k p q))
  have h_step_31185 := closed _ (complex_analytic_of_norm_lem (a aux_sym_8753)) fun j p q => h_step_49418 j p q (a aux_sym_8753) h_step_53128
  have h_step_23016 := closed _ (complex_of_norm_lem_5 D) fun j p q => h_step_49418 j p q
  have h_step_8598 := closed _ (complex_lem_353 n0 D) fun j p q => h_step_47276 j p q
  have h_step_5008 : (M (a aux_sym_8753)).det ≠ 0 := by rw [hM1, Matrix.det_one]; exact one_ne_zero
  have h_step_905 : ∀ᶠ w in 𝓝 (a aux_sym_8753), (M w).det ≠ 0 := h_step_31185.1.continuousAt.eventually_ne h_step_5008
  have h_step_35989 : ∀ i p q, ∀ᶠ u in 𝓝 aux_sym_8753, a u ∈ D ∧ δ i p q (a u) = 0 := by
    intro i p q
    have hΔ : ∀ᶠ u in 𝓝 aux_sym_8753, u ∈ Δ := h_step_38998.isOpen.mem_nhds hu2
    have h_step_3854 : ∀ᶠ u in 𝓝 aux_sym_8753, (M (a u)).det ≠ 0 :=
      (h_step_38998.aux_sym_5420 aux_sym_8753 hu2).continuousAt.tendsto.eventually h_step_905
    filter_upwards [hΔ, h_step_3854] with u hu aux_sym_6395
    refine ⟨h_step_38998.maps hu, ?_⟩
    have h_step_26873 := submodule_complex_mem_of_lin_indep_lem_2 (fun j => ω j (a u)) K (hindep _ aux_sym_6395)
      (fun K' hK' => h_step_31612 u hu K' hK') i
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h_step_26873
    have hPi : P (ω i (a u)) = M (a u) *ᵥ c := by rw [← hc, h_step_4334]
    have hadj : (M (a u)).adjugate *ᵥ P (ω i (a u)) = (M (a u)).det • c := by
      rw [hPi, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    have hentry : ω i (a u) p q = ∑ k, c k * ω k (a u) p q := by
      rw [← hc, Matrix.sum_apply]
      simp [Matrix.smul_apply]
    rw [hδ, hadj, hentry, Finset.mul_sum]
    simp [mul_assoc]
  have aux_sym_6647 : ∀ i p q, ∀ w ∈ D, δ i p q w = 0 := fun i p q =>
    (n1 d).1 D (δ i p q) a aux_sym_8753 h_step_38998.fld_1737 h_step_38998.conv.isPreconnected (h_step_23016.2.2 i p q)
      (h_step_8598.2.2 i p q) (h_step_38998.ind aux_sym_8753 hu2) (h_step_35989 i p q)
  refine ⟨aux_sym_8753, hu2, K, fun i k w => ((M w).det)⁻¹ * ((M w).adjugate *ᵥ P (ω i w)) k,
    fun i k => (h_step_31185.1.inv h_step_5008).mul (h_step_31185.2.1 i k), ?_⟩
  filter_upwards [h_step_905, h_step_38998.fld_1737.mem_nhds h_step_53128] with w aux_sym_6395 h_step_37703
  refine ⟨hindep w aux_sym_6395, fun i => ?_⟩
  ext p q
  have h := aux_sym_6647 i p q w h_step_37703
  rw [hδ] at h
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum, eq_comm, inv_mul_eq_iff_eq_mul₀ aux_sym_6395]
  linear_combination -h

end aux_sym_9078.aux_sym_5475
