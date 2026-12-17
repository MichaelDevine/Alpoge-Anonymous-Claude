import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix60
import Proofs.MvPolynomial.MvpolyPolySubmoduleExists2
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyNeZero24
import Proofs.MvPolynomial.MvpolyMatrixTraceIff
import Proofs.MvPolynomial.MvpolyMatrixRingHomIff5
import Proofs.MvPolynomial.MvpolyPolySubmodule51
import Proofs.MvPolynomial.MvpolyMatrixSubgroup25

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs6331
open aux_sym_6671 aux_sym_6671.AuxStruct54 MvPolynomial Matrix aux_sym_6671.W.AuxNs3346 aux_sym_6671.aux_sym_7188.A aux_sym_6671.aux_sym_7188.K aux_sym_6671.aux_sym_10278.AuxNs3009 aux_sym_6671.aux_sym_10665.P Filter Topology
open W (Int AuxNs292 aux_decl_190)
open aux_sym_10278.U (aux_lem_15407 eq_of_mvpoly_complex_lem_40)
theorem aux_sym_5033 : mvpolyComplexEvalDef_25 := by
  intro e Δ A κ _ Y z V aux_sym_4779 hd ⟨M, ind⟩ x hx j P hP v
  classical
  have : IsDomain (aux_sym_7723 Y 1 z) := aux_lem_17630 aux_sym_4779 (by_contra fun hn => one_ne_zero (ind 0 1 (isHomogeneous_one _ _) fun y hy => absurd ⟨y, hy⟩ hn))
  obtain ⟨a, nn⟩ := K.AuxStruct196.aux_sym_3290 (Y := Y) (z := z) hd
  refine eval_iff_of_mvpoly_complex_lem_5.1 ((eval_iff_of_mvpoly_complex_lem_4 hP).2 v) x (by_contra fun n => ?_)
  obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem _).1 (Subspace.biUnion_ne_univ_of_top_notMem
    (s := (nn.aux_sym_347 (aux_decl_188 a x ∘ some)).toFinset.image fun v => LinearMap.ker (dotProductBilin ℂ ℂ (v - x))) fun m => by
      obtain ⟨v, v1, v2⟩ := Finset.mem_image.1 m
      exact n (sub_eq_zero.1 (dotProduct_eq_zero _ fun w => v2.ge (Submodule.mem_top (x := w))) ▸ ((Set.Finite.mem_toFinset _).1 v1).1))
  obtain ⟨-, n, n1, H, aux_sym_1403, aux_sym_3308⟩ := aux_decl_78 hd _ ((aux_iff_lem_877 (Y := Y) (u := z) (g := L fun p => M p.1 p.2) (of_complex_lem_971 _)).2 (by
    simp only [eval_eq_of_complex_lem_11]; exact ind)) 1 (L (aux_sym_1666 a b)) (fun o => by rw [option_eq_lem_20]; exact of_complex_lem_971 _ o) nn
  have hH := aeval_of_mvpoly_complex_lem_5 (aux_sym_1666 a b) (show H.IsHomogeneous n by simpa only [option_eq_lem_20, mul_one, IsHomogeneous] using aux_sym_1403.hom)
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := up (L (aux_sym_1666 a b)) (fun T t s => nn T t fun j => s (some j)) (aux_decl_188 (aux_sym_1666 a b) x) fun F hF => by
    obtain ⟨G, rfl⟩ := (aux_sym_3308 F).1 hF
    rw [map_mul, ← aeval_eval_eq_of_mvpoly_lem_8, hx n n1 _ hH ((eval_iff_of_mvpoly_complex_lem_4 hH).1 ((aux_sym_3308 H).2 dvd_rfl)), zero_mul]
  simp only [eval_eq_of_complex_lem_11] at aux_sym_2416
  refine hb (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2
    ⟨aux_sym_3055, funext fun j => aux_sym_2416 (some j)⟩))) (show (w - x) ⬝ᵥ b = 0 from ?_))
  rw [dotProduct_comm, dotProduct_sub]
  exact sub_eq_zero.2 (aux_sym_2416 none)

section
variable {A κ : Type} [Fintype κ] {Y : Set A} {k : ℕ} {z : A → κ → ℂ} {f : A → ℂ}
theorem mvpoly_complex_ne_zero_of_option_lem_2 {u : A → Option κ → ℂ} [IsDomain (aux_sym_7723 Y (aux_sym_8840 k) u)] (all : ∀ T, aux_sym_995 T → (∀ i, aux_sym_3475 Y (aux_sym_8840 k) u (X (some i)) ∈ T) → ∀ x, x ∈ T)
    (pt : ∀ R, aux_sym_3475 Y (aux_sym_8840 k) u (rename some R) ≠ 0 → ∃ x ∈ aux_sym_10149 Y (aux_sym_8840 k) u, eval x (rename some R) ≠ 0 ∧ ∀ x' ∈ aux_sym_1100 Y (aux_sym_8840 k) u,
      x' ∘ some = x ∘ some → x' = x) : ∃ P Q : MvPolynomial κ ℂ, aux_sym_3475 Y (aux_sym_8840 k) u (rename some Q) ≠ 0 ∧
        aux_sym_3475 Y (aux_sym_8840 k) u (X none) * aux_sym_3475 Y (aux_sym_8840 k) u (rename some Q) = aux_sym_3475 Y (aux_sym_8840 k) u (rename some P) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = aux_sym_3475 Y (aux_sym_8840 k) u := ⟨_, rfl⟩
  have aux_sym_6786 : Function.Surjective Φ.toRingHom := hΦ ▸ aux_surjective_lem_44
  have pi : ∀ P, Φ P = 0 ↔ ∀ x ∈ aux_sym_10149 Y (aux_sym_8840 k) u, eval x P = 0 := fun P => hΦ ▸ aux_iff_lem_883
  let S := (Φ.comp (rename some)).range
  haveI : Algebra.IsIntegral S (aux_sym_7723 Y (aux_sym_8840 k) u) := ⟨of_alg_hom_subalgebra_lem _ all S fun i => ⟨⟨_, X i, rfl⟩, hΦ ▸ congrArg Φ (rename_X _ i)⟩⟩
  haveI : Algebra.FiniteType ℂ (aux_sym_7723 Y (aux_sym_8840 k) u) := .of_surjective Φ aux_sym_6786
  haveI := Algebra.FiniteType.of_restrictScalars_finiteType ℂ S (aux_sym_7723 Y (aux_sym_8840 k) u)
  haveI : Module.Finite S (aux_sym_7723 Y (aux_sym_8840 k) u) := Algebra.IsIntegral.finite
  haveI : CharZero S := charZero_of_injective_algebraMap (algebraMap ℂ S).injective
  obtain ⟨⟨_, R, rfl⟩, aux_sym_6612, H⟩ := aux_lem_15407 S (aux_sym_7723 Y (aux_sym_8840 k) u)
  obtain ⟨x, x1, aux_sym_9368, aux_sym_1952⟩ := pt R (by rw [← hΦ]; exact fun z => aux_sym_6612 (Subtype.ext z))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : aux_sym_7723 Y (aux_sym_8840 k) u →+* ℂ, ∀ P, ψ (Φ P) = eval x P := ⟨Φ.toRingHom.liftOfSurjective aux_sym_6786
    ⟨eval x, fun P z => (pi P).1 z x x1⟩, Φ.toRingHom.liftOfRightInverse_comp_apply _ _ _⟩
  obtain ⟨⟨_, P, rfl⟩, ⟨_, Q, rfl⟩, q0, e⟩ := H ψ ((hψ _).trans_ne aux_sym_9368) (fun ψ' c => by
    have e2 : ∀ Q, ψ' (Φ (rename some Q)) = eval x (rename some Q) := fun Q => (c ⟨_, Q, rfl⟩).trans (hψ _)
    have aux_sym_7858 : ∀ P, ψ' (Φ P) = eval (fun o => ψ' (Φ (X o))) P := RingHom.congr_fun (ringHom_ext (f := ψ'.comp Φ.toRingHom)
      (g := eval fun o => ψ' (Φ (X o))) (fun c => by
        have := e2 (C c)
        rw [rename_C, eval_C] at this
        exact this.trans (eval_C c).symm) fun o => (eval_X (f := fun o => ψ' (Φ (X o))) o).symm)
    have := aux_sym_1952 (fun o => ψ' (Φ (X o))) (fun P z => by rw [← aux_sym_7858, (pi P).2 z, map_zero])
      (funext fun i => by
        have := e2 (X i)
        rwa [rename_X, eval_X] at this)
    exact RingHom.ext (aux_sym_6786.forall.2 fun P => (aux_sym_7858 P).trans ((congrArg (eval · P) this).trans (hψ P).symm))) (Φ (X none))
  rw [← hΦ]
  exact ⟨P, Q, fun z => q0 (Subtype.ext z), e⟩
theorem aux_sym_10745 {u : A → Option κ → ℂ} [IsDomain (aux_sym_7723 Y (aux_sym_8840 k) u)] (all : ∀ T, aux_sym_995 T → (∀ i, aux_sym_3475 Y (aux_sym_8840 k) u (X (some i)) ∈ T) → ∀ x, x ∈ T)
    (pt : ∀ R, aux_sym_3475 Y (aux_sym_8840 k) u (rename some R) ≠ 0 → ∃ x ∈ aux_sym_10149 Y (aux_sym_8840 k) u, eval x (rename some R) ≠ 0 ∧ ∀ x' ∈ aux_sym_1100 Y (aux_sym_8840 k) u,
      x' ∘ some = x ∘ some → x' = x) : ∃ (i : ℕ) (P Q : MvPolynomial κ ℂ), P.IsHomogeneous (i + k) ∧ Q.IsHomogeneous i ∧
        (∃ y ∈ Y, eval (u y ∘ some) Q ≠ 0) ∧ ∀ y ∈ Y, u y none * eval (u y ∘ some) Q = eval (u y ∘ some) P := by
  obtain ⟨P, Q, q0, e⟩ := mvpoly_complex_ne_zero_of_option_lem_2 all pt
  have aux_sym_1009 := eq_of_mvpoly_complex_lem_40 (Y := Y) (w := aux_sym_8840 k) (u := u) (ι := some) fun _ => rfl
  rw [← map_mul, ← sub_eq_zero, ← map_sub, of_complex_lem_267, map_sub, map_mul, sub_eq_zero, aux_sym_1009, aux_sym_1009] at e
  rw [Ne, of_complex_lem_267, aux_sym_1009] at q0
  obtain ⟨i, -, y, hy⟩ := poly_coeff_ne_zero_of_mvpoly_lem Y 1 (u · ∘ some) Q q0
  rw [aux_lem_10041] at hy
  refine ⟨i, weightedHomogeneousComponent 1 (i + k) P, weightedHomogeneousComponent 1 i Q,
    weightedHomogeneousComponent_isWeightedHomogeneous (i + k) P, weightedHomogeneousComponent_isWeightedHomogeneous i Q,
    ⟨y, y.2, hy⟩, fun y m => ?_⟩
  have := congrArg (Polynomial.coeff · (i + k)) (congrFun e ⟨y, m⟩)
  beta_reduce at this
  rwa [Pi.mul_apply, poly_eq_of_mvpoly_lem_9 Y (aux_sym_8840 k) u (j := k) (isWeightedHomogeneous_X ℂ (aux_sym_8840 k) none), eval_X, mul_assoc,
    Polynomial.coeff_X_pow_mul, Polynomial.coeff_C_mul, aux_lem_10041, aux_lem_10041] at this
omit [Fintype κ] in
theorem ne_zero_of_mvpoly_alg_hom_lem_6 {σ 𝔄 : Type} [CommRing 𝔄] [IsDomain 𝔄] [Algebra ℂ 𝔄] (Φ : MvPolynomial σ ℂ →ₐ[ℂ] 𝔄) (aux_sym_6786 : Function.Surjective Φ) (ι : κ → σ)
    (al : ∀ T, aux_sym_995 T → (∀ i, Φ (X (ι i)) ∈ T) → ∀ x, x ∈ T) {χ} (c : Φ χ ≠ 0) : ∃ h q, Φ (rename ι h) ≠ 0 ∧ Φ (rename ι h - χ * q) = 0 := by
  obtain ⟨⟨_, h, rfl⟩, h0, q, hq⟩ := (of_alg_hom_subalgebra_lem _ al (Φ.comp (rename ι)).range (fun i => ⟨⟨_, X i, rfl⟩, congrArg Φ (rename_X _ i)⟩)
    (Φ χ)).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero c)
  obtain ⟨q, rfl⟩ := aux_sym_6786 q
  exact ⟨h, q, fun e => h0 (Subtype.ext e), by rw [map_sub, map_mul]; exact sub_eq_zero.2 hq⟩
theorem of_matrix_complex_lem_65 {τ : Type} [Fintype τ] {M : Matrix τ κ ℂ} (h : Int Y Set.univ k f fun y => M *ᵥ z y) : Int Y Set.univ k f z := by
  obtain ⟨P, p1, p2, aux_sym_838⟩ := h
  refine ⟨P.map (aeval (L fun p => M p.1 p.2)).toRingHom, p1.map _, fun m => ⟨?_, fun _ => trivial⟩, fun y m => ?_⟩
  · rw [p1.natDegree_map, Polynomial.coeff_map]
    exact aeval_of_mvpoly_complex_lem_5 _ (p2 m).1
  · rw [Polynomial.eval₂_map]
    exact (congrArg (P.eval₂ · _) (RingHom.ext (aeval_eval_eq_of_mvpoly_lem_8 _ _))).trans (aux_sym_838 y m)
theorem aux_sym_7720 (h : Int Y Set.univ k f z) (n : ∀ y ∈ Y, z y ≠ 0) : ∃ C : ℝ, ∀ y ∈ Y, ‖f y‖ ≤ C * ‖z y‖ ^ k := by
  obtain ⟨P, p1, p2, aux_sym_838⟩ := h
  obtain ⟨C, c⟩ := aux_sym_7188.V.aux_decl_379 P p1 0
  obtain ⟨ε, e0, c⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 c
  refine ⟨C / ε ^ k, fun y m => ?_⟩
  have z0 := norm_pos_iff.2 (n y m)
  have l : ‖((ε / ‖z y‖ : ℝ) : ℂ)‖ = ε / ‖z y‖ := Complex.norm_of_nonneg (div_pos e0 z0).le
  have := c (x := ((ε / ‖z y‖ : ℝ) : ℂ) • z y) (by rw [mem_closedBall_zero_iff, norm_smul, l, div_mul_cancel₀ _ z0.ne']) _
    ((W.AuxNs6496.aux_sym_3318 (RingHom.id ℂ) (fun m => (p2 m).1) _ (f y) (z y)).trans (mul_eq_zero_of_right _ (aux_sym_838 y m)))
  rwa [norm_mul, norm_pow, l, div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos z0 k), ← le_div_iff₀' (pow_pos e0 k),
    ← div_mul_eq_mul_div] at this
omit [Fintype κ] in
theorem aux_lem_4247 {n : ℕ} {p : Fin n → MvPolynomial κ ℂ} (h : ∀ i, (p i).IsHomogeneous ((n - i) * k))
    (e : ∀ y ∈ Y, f y ^ n + ∑ i, eval (z y) (p i) * f y ^ (i : ℕ) = 0) : Int Y Set.univ k f z := by
  refine aux_sym_6529.AuxNs5161.hint (Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt p)) fun y m l _ => ?_
  rw [← mul_zero ((l ^ k) ^ n), ← e y m, mul_add, Finset.mul_sum]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, mul_pow]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [aux_eq_lem_10476 (h i), mul_comm _ k, pow_mul, ← pow_sub_mul_pow (l ^ k) i.2.le]
  ring
end

variable {D : AuxStruct54} {M w r j d δ : ℕ} {z : aux_sym_3583 D.n ℝ → Fin r → ℂ} {f g : aux_sym_3583 D.n ℝ → ℂ} {β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ} {cd : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D) → ℂ}
variable (D M w z) in
structure aux_sym_4890 : Prop where
  m0 : 0 < M
  aux_sym_9946 : 3 ∣ M
  aux_sym_6643 : 0 < w
  aux_sym_4243 : ∀ i, D.AuxStruct153 M w (z · i)
  ne : ∀ y ∈ D.X, z y ≠ 0
  aux_sym_2926 : ∀ k f, D.AuxStruct153 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k
  sep : ∀ x ∈ D.X, ∀ x' ∈ D.X, aux_sym_9078.aux_sym_5591 (z x) (z x') → ∃ γ ∈ D.aux_sym_5807 M, x' = aux_sym_47 γ x
theorem aux_sym_4890.ev (S : aux_sym_4890 D M w z) {P : MvPolynomial (Fin r) ℂ} (h : P.IsHomogeneous j) : D.AuxStruct153 M (w * j) fun y => eval (z y) P := by
  exact eval_of_mvpoly_complex_lem (wt := 1) (by simpa using S.aux_sym_4243) h
theorem aux_sym_4890.aux_sym_4960 (S : aux_sym_4890 D M w z) (hf : D.AuxStruct153 M (w * j) f) : aux_sym_7188.K.aux_sym_9860 M w z (aux_sym_8840 j) (fun y o => o.elim (f y) (z y)) some := by
  exact ⟨fun o => by cases o; exacts [hf, by simpa using S.aux_sym_4243 _], fun _ => rfl, fun _ _ => rfl⟩
variable (c : AuxStruct245 D β cd)
include c
theorem aux_sym_10746 {a b : aux_sym_3583 D.n ℝ → ℝ} (ha : ContinuousOn a D.X) (hb : ContinuousOn b D.X) (hg : D.aux_sym_8435 g) (aux_sym_6713 : ∃ y ∈ D.X, g y ≠ 0)
    (h : ∀ y ∈ D.X, g y ≠ 0 → a y ≤ b y) : ∀ y ∈ D.X, a y ≤ b y := by
  intro y m
  obtain ⟨x, x1, aux_sym_9368⟩ := aux_sym_6713
  have o := c.op.mem_nhds (c.inv y m).1
  have t : ∀ a : aux_sym_3583 D.n ℝ → ℝ, ContinuousOn a D.X → Tendsto (fun v => a (aux_sym_7188.aux_sym_283 D β v)) (𝓝 (cd y)) (𝓝 (a y)) := fun a ha =>
    ((ha.comp c.cp fun v q => (c.mem v q).1).continuousAt o).tendsto.mono_right (congrArg (fun x => 𝓝 (a x)) (c.inv y m).2).le
  refine le_of_tendsto_of_tendsto_of_frequently (t a ha) (t b hb) fun n => aux_sym_9368 ?_
  rw [← (c.inv x x1).2]
  refine (c.aux_sym_5420 hg).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.aux_sym_3836.isPreconnected (c.inv y m).1 ?_ (c.inv x x1).1
  filter_upwards [n, o] with v a q
  exact by_contra fun e => a (h _ (c.mem v q).1 e)
theorem aux_sym_4890.aux_sym_7649 (S : aux_sym_4890 D M w z) (cn : aux_sym_10665.auxDef_10560) (h_step_5116 : aux_sym_10665.subalgebraComplexDef_3) (aux_sym_4077 : aux_sym_6529.auxDef_9049) {R 𝒟 : MvPolynomial (Fin r) ℂ} (hR : R.IsHomogeneous (δ + d))
    (h_step_24746 : 𝒟.IsHomogeneous δ) (d0 : ∃ y ∈ D.X, eval (z y) 𝒟 ≠ 0)
    (h : Int {y ∈ D.X | eval (z y) 𝒟 ≠ 0} Set.univ d (fun y => eval (z y) R / eval (z y) 𝒟) z) :
    ∃ φ, D.AuxStruct153 M (w * d) φ ∧ ∀ y ∈ D.X, eval (z y) R = φ y * eval (z y) 𝒟 := by
  obtain ⟨C, hC⟩ := aux_sym_7720 h fun y m => S.ne y m.1
  have a := S.ev hR
  have b := S.ev h_step_24746
  have aux_sym_7755 : ContinuousOn (fun y => C * ‖z y‖ ^ d) D.X :=
    continuousOn_const.mul ((continuousOn_pi.2 fun i => c.aux_decl_22 (S.aux_sym_4243 i).1.1).norm.pow d)
  obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := aux_sym_4077 _ _ _ _ c.op c.aux_sym_3836.isPreconnected (c.aux_sym_5811.1 a.1.1) (c.aux_sym_5811.1 b.1.1)
    (d0.elim fun y m => ⟨_, (c.inv y m.1).1, by rw [(c.inv y m.1).2]; exact m.2⟩) fun v m => ⟨_, by
      filter_upwards [((aux_sym_7755.comp c.cp fun v q => (c.mem v q).1).continuousAt (c.op.mem_nhds m)).eventually_lt continuousAt_const
        (lt_add_one _), c.op.mem_nhds m] with x l o
      exact (aux_sym_10746 c (c.aux_decl_22 a.1.1).norm (aux_sym_7755.mul (c.aux_decl_22 b.1.1).norm) b.1.1 d0 (fun y m n => (div_le_iff₀ (norm_pos_iff.2 n)).1
        ((norm_div _ _).ge.trans (hC y ⟨m, n⟩))) _ (c.mem x o).1).trans (mul_le_mul_of_nonneg_right l.le (norm_nonneg _))⟩
  have e : ∀ y ∈ D.X, eval (z y) R = q (cd y) * eval (z y) 𝒟 := fun y m => by simpa only [(c.inv y m).2] using aux_sym_1492 _ (c.inv y m).1
  have ho : D.aux_sym_8435 fun y => q (cd y) := c.aux_sym_5811.2 (aux_sym_1323.congr fun v m => by rw [(c.mem v m).2])
  have aux_sym_5355 : (fun y => q (cd y)) ∈ D.aux_sym_4913 := by
    choose K k hk using fun i => (S.aux_sym_4243 i).1.2
    refine ⟨ho, |C| * (∑ i, |K i|) ^ d, (∑ i, k i) * d, fun y m => (aux_sym_10746 c (c.aux_decl_22 ho).norm aux_sym_7755 b.1.1 d0 (fun y m n => by
      simpa only [e y m, mul_div_cancel_right₀ _ n] using hC y ⟨m, n⟩) y m).trans ?_⟩
    rw [pow_mul, mul_assoc, ← mul_pow]
    refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      (hk i y m).trans (mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i))) (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Finset.single_le_sum
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (by positivity) (by positivity))) d) (by positivity) (abs_nonneg _)
  refine ⟨_, ⟨aux_sym_5355, fun γ m y x => ?_⟩, e⟩
  have aux_sym_1524 := aux_sym_10278.AuxNs5612.aux_decl_416 ((aux_sym_6529.AuxNs5161.aux_sym_5190 S.m0 S.aux_sym_9946).1 m)
  refine (div_eq_iff (pow_ne_zero _ (aux_sym_8275 cn aux_sym_1524 x).1)).1 (sub_eq_zero.1 ((c.aux_sym_10829 ((aux_sym_10006 D).sub_mem (((h_step_5116 D).2.2 γ (w * d) _ aux_sym_1524).1 aux_sym_5355) aux_sym_5355).1
    b.1.1 fun y x => ?_).resolve_right (fun n => d0.elim fun y m => m.2 (n y m.1)) y x)) |>.trans (mul_comm _ _)
  have aux_sym_3336 := (aux_sym_8275 cn aux_sym_1524 x).1
  have e1 := e _ (aux_sym_9938 aux_sym_1524 x)
  rw [show eval _ R = D.aux_sym_9256 (aux_sym_10665.aux_sym_364 D γ) y ^ _ * eval _ R from a.2 γ m y x, show eval _ 𝒟 = D.aux_sym_9256 (aux_sym_10665.aux_sym_364 D γ) y ^ _ * eval _ 𝒟 from
    b.2 γ m y x, e y x, mul_add, pow_add, mul_assoc, mul_left_comm (q _)] at e1
  simp only [Pi.sub_apply, aux_sym_10665.aux_sym_120]
  field_simp
  linear_combination -(mul_left_cancel₀ (pow_ne_zero _ aux_sym_3336) e1)
omit c in
theorem aux_lem_5519 {r' k : ℕ} {u : _ → Option (Fin r) → ℂ} {θ : _ → Fin r' → ℂ} (aux_sym_4960 : aux_sym_7188.K.aux_sym_9860 M w z (aux_sym_8840 j) u some) (aux_sym_6643 : 0 < w)
    (it : ∀ k f, D.AuxStruct153 M (w * k) f → Int D.X Set.univ k f z) (h_step_4978 : ∀ i, D.AuxStruct153 M k (θ · i)) (T) (t : aux_sym_995 T)
    (s : ∀ i, aux_sym_3475 D.X (Sum.elim (fun o => w * aux_sym_8840 j o) fun _ => k) (fun y => Sum.elim (u y) (θ y)) (X (.inl (some i))) ∈ T) (x) : x ∈ T := by
  have aux_sym_5634 := isWeightedHomogeneous_X ℂ (Sum.elim (fun o : Option (Fin r) => w * aux_sym_8840 j o) fun _ : Fin r' => k)
  have x1 := fun i => aux_sym_5634 (.inl (some i))
  simp only [Sum.elim_inl, aux_sym_4960.one, mul_one] at x1
  refine gen T (fun o => ?_) x
  cases o with
  | inl o =>
    refine aux_lem_29077 (a := w) (k := aux_sym_8840 j o) (g := fun i : Fin r => (X (Sum.inl (some i)) : MvPolynomial (Option (Fin r) ⊕ Fin r') ℂ))
      x1 ?_ ?_ t s
    · have := aux_sym_5634 (.inl o)
      rwa [Sum.elim_inl] at this
    · simp only [eval_X, Sum.elim_inl, aux_sym_4960.eq]
      exact it _ _ (aux_sym_4960.aux_sym_4243 o)
  | inr i =>
    refine aux_lem_23215 t aux_sym_6643 ?_
    rw [← map_pow (aux_sym_3475 D.X _ _)]
    refine aux_lem_29077 (a := w) (k := k) (g := fun i : Fin r => (X (Sum.inl (some i)) : MvPolynomial (Option (Fin r) ⊕ Fin r') ℂ))
      x1 ?_ ?_ t s
    · have := (aux_sym_5634 (.inr i)).pow w
      rwa [Sum.elim_inr, smul_eq_mul] at this
    · simp only [map_pow, eval_X, Sum.elim_inl, Sum.elim_inr, aux_sym_4960.eq]
      exact it _ _ (aux_sym_7250 (h_step_4978 i) w)
theorem aux_sym_4890.aux_sym_90 (S : aux_sym_4890 D M w z) (aux_sym_10261 : auxDef_369) (it : ∀ k f, D.AuxStruct153 M (w * k) f → Int D.X Set.univ k f z) {u : _ → Option (Fin r) → ℂ}
    (aux_sym_4960 : aux_sym_7188.K.aux_sym_9860 M w z (aux_sym_8840 j) u some) : ∃ h i, (∃ x ∈ aux_sym_10149 D.X (aux_sym_8840 j) u, eval (x ∘ some) h ≠ 0) ∧ ∀ x ∈ aux_sym_1100 D.X (aux_sym_8840 j) u,
      eval (x ∘ some) h ≠ 0 → x ∈ aux_sym_10149 D.X (aux_sym_8840 j) u ∧ x (some i) ≠ 0 := by
  obtain ⟨r', θ, 𝒯, b⟩ := aux_sym_10261 D M S.m0 S.aux_sym_9946
  obtain ⟨k, aux_sym_5270, hk⟩ := b.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero aux_sym_5270.ne'
  have h_step_4978 : ∀ i, D.AuxStruct153 M (k + 1) (θ · i) := fun i => by simpa using (hk 1 _).2 ⟨X i, isHomogeneous_X ℂ i, fun y _ => (eval_X i).symm⟩
  have := c.aux_sym_94 (k := 1) (wt := Sum.elim (fun o => w * aux_sym_8840 j o) fun _ => k + 1) (u := fun y => Sum.elim (u y) (θ y)) fun o => by
    rw [one_mul]
    cases o
    exacts [aux_sym_4960.aux_sym_4243 _, h_step_4978 _]
  have al := aux_lem_5519 aux_sym_4960 S.aux_sym_6643 it h_step_4978
  obtain ⟨T, t1, t2⟩ := b.model.aux_sym_4076 _ aux_sym_4150
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (b.model.ne _ aux_sym_4150)
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.1 (S.ne _ aux_sym_4150)
  obtain ⟨h, q, h0, hq⟩ := ne_zero_of_mvpoly_alg_hom_lem_6 (aux_sym_3475 D.X (Sum.elim (fun o => w * aux_sym_8840 j o) fun _ => k + 1) fun y => Sum.elim (u y) (θ y)) aux_surjective_lem_44
    (fun i => .inl (some i)) al (χ := X (.inl (some i₁)) * (X (.inr i₀) * ∏ i ∈ T, X (.inr i))) fun e => by
      have := aux_iff_lem_883.1 e _ ⟨_, aux_sym_4150, 1, rfl⟩
      simp only [map_mul, map_prod, eval_X, one_pow, one_mul, Sum.elim_inl, Sum.elim_inr, aux_sym_4960.eq] at this
      exact mul_ne_zero hi₁ (mul_ne_zero hi₀ t2) this
  rw [aux_iff_lem_883] at hq
  refine ⟨h, i₁, by_contra fun n => h0 (aux_iff_lem_883.2 ?_), fun x a e => ?_⟩
  · rintro _ ⟨y, m, l, rfl⟩
    rw [eval_rename]
    refine by_contra fun e => n ⟨_, ⟨y, m, l ^ w, rfl⟩, ?_⟩
    simp only [Function.comp_def, Sum.elim_inl, pow_mul l w] at e ⊢
    exact e
  have := up (Y := D.X) (w := Sum.elim (fun o => w * aux_sym_8840 j o) fun _ : Fin r' => k + 1) (u := fun y => Sum.elim (u y) (θ y))
    fun o : Option (Fin r) => (X (Sum.inl o) : MvPolynomial (Option (Fin r) ⊕ Fin r') ℂ)
  obtain ⟨v, v1, v2⟩ := this (fun T t s => al T t fun i => s (some i)) x fun F hF => a F (by
    rintro _ ⟨y, hy, l, rfl⟩
    obtain ⟨l, rfl⟩ := IsAlgClosed.exists_pow_nat_eq l S.aux_sym_6643
    have := aux_iff_lem_883.1 hF _ ⟨y, hy, l, rfl⟩
    rw [aeval_eq_lem_122] at this
    simpa only [eval_X, Sum.elim_inl, pow_mul] using this)
  simp only [eval_X] at v2
  obtain rfl : v ∘ .inl = x := funext v2
  have e2 := v1 _ hq
  rw [map_sub, sub_eq_zero, eval_rename, show (v ∘ fun i => Sum.inl (some i)) = (v ∘ .inl) ∘ some from rfl] at e2
  have aux_sym_7858 := e2.symm.trans_ne e
  simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff] at aux_sym_7858
  exact ⟨of_complex_eval_lem_2 aux_sym_4960 b.model (fun j f a => (hk j f).1 a) v1 aux_sym_7858.1.1 (Function.ne_iff.2 ⟨i₀, aux_sym_7858.1.2.1⟩) ⟨T, t1, aux_sym_7858.1.2.2⟩, aux_sym_7858.1.1⟩
theorem aux_sym_4890.mvpoly_complex_ne_zero_of_option_lem_3 (S : aux_sym_4890 D M w z) (aux_sym_10261 : auxDef_369) (it : ∀ k f, D.AuxStruct153 M (w * k) f → Int D.X Set.univ k f z) {u : _ → Option (Fin r) → ℂ}
    (aux_sym_4960 : aux_sym_7188.K.aux_sym_9860 M w z (aux_sym_8840 j) u some) : ∃ (i : ℕ) (P Q : MvPolynomial (Fin r) ℂ), P.IsHomogeneous (i + j) ∧ Q.IsHomogeneous i ∧
      (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧ ∀ y ∈ D.X, u y none * eval (z y) Q = eval (z y) P := by
  simp only [show ∀ y, z y = u y ∘ some from fun y => funext fun i => (aux_sym_4960.eq y i).symm]
  obtain ⟨h, i₁, ⟨x, x1, aux_sym_9368⟩, hh⟩ := S.aux_sym_90 c aux_sym_10261 it aux_sym_4960
  have := c.aux_sym_94 aux_sym_4960.aux_sym_4243
  refine aux_sym_10745 (fun T t s => gen T fun o => aux_lem_29077 (a := 1) (k := aux_sym_8840 j o) (g := fun i => X (some i))
    (fun i => isWeightedHomogeneous_X ℂ (aux_sym_8840 j) (some i)) (by rw [one_mul]; exact isWeightedHomogeneous_X ℂ (aux_sym_8840 j) o)
    (by simpa only [eval_X, aux_sym_4960.eq] using it _ _ (aux_sym_4960.aux_sym_4243 o)) t s) fun R aux_sym_6612 => ?_
  obtain ⟨_, ⟨y, m, l, rfl⟩, e1⟩ : ∃ x ∈ aux_sym_10149 D.X (aux_sym_8840 j) u, eval x (rename some R * rename some h) ≠ 0 := by
    by_contra! n
    rw [← aux_iff_lem_883, map_mul] at n
    exact mul_ne_zero aux_sym_6612 (fun e => aux_sym_9368 (by rw [← eval_rename]; exact aux_iff_lem_883.1 e x x1)) n
  rw [map_mul, mul_ne_zero_iff] at e1
  refine ⟨_, ⟨y, m, l, rfl⟩, e1.1, fun x' a e => ?_⟩
  obtain ⟨⟨y', m', l', rfl⟩, n1⟩ := hh x' a (by rw [e, ← eval_rename]; exact e1.2)
  have aux_sym_6595 := congrFun e
  simp only [Function.comp, aux_sym_4960.one, aux_sym_4960.eq, pow_one] at aux_sym_6595 n1
  have aux_sym_6544 := mul_ne_zero_iff.1 ((aux_sym_6595 i₁).symm.trans_ne n1)
  have aux_sym_1186 := left_ne_zero_of_mul n1
  obtain ⟨γ, a1, rfl⟩ := S.sep y m y' m' ⟨l / l', div_ne_zero aux_sym_6544.1 aux_sym_1186,
    funext fun i => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← aux_sym_6595, mul_div_cancel_left₀ _ aux_sym_1186]⟩
  have aux_sym_8197 := aux_sym_6595 i₁
  rw [show z _ i₁ = _ * z y i₁ from (S.aux_sym_4243 i₁).2 γ a1 y m, ← mul_assoc, mul_left_inj' aux_sym_6544.2] at aux_sym_8197
  exact funext fun o => by rw [show u _ o = _ * u y o from (aux_sym_4960.aux_sym_4243 o).2 γ a1 y m, ← aux_sym_8197, mul_pow, pow_mul, mul_assoc]
theorem aux_sym_4890.aux_sym_5256 (S : aux_sym_4890 D M w z) (aux_sym_10261 : auxDef_369) (it : ∀ k f, D.AuxStruct153 M (w * k) f → Int D.X Set.univ k f z) (hf : D.AuxStruct153 M (w * j) f) :
    ∃ (i : ℕ) (P Q : MvPolynomial (Fin r) ℂ), P.IsHomogeneous (i + j) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y * eval (z y) Q = eval (z y) P := by
  simpa only [Option.elim_none] using S.mvpoly_complex_ne_zero_of_option_lem_3 c aux_sym_10261 it (S.aux_sym_4960 hf)

end aux_sym_4729.aux_sym_6445.AuxNs6331
