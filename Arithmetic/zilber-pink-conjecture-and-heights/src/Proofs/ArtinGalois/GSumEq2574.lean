import Proofs.ComplexAnalytic.GLogCardSum

set_option autoImplicit false
noncomputable section
namespace PureShimura.G
open MvPolynomial Filter Topology Set

theorem sum_eq_lem_2574 {R A μ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype μ] (c : μ → A) (D : μ → Derivation R A A) :
    ∃ Δ : Derivation R A A, ∀ f, Δ f = ∑ k, c k * D k f := ⟨∑ k, c k • D k, fun f =>
  (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := R) (A := A) (M := A)) _ _) f).trans (Finset.sum_apply _ _ _)⟩

theorem polynomial_rings_eq_of_mvpoly_poly_lem_288 {K S κ κ' : Type} [CommRing K] [CommRing S] [Algebra K ℂ] [Algebra S ℂ] (p : κ → ℂ)
    (h : ∀ x, algebraMap K ℂ x ∈ range (algebraMap S ℂ)) (hp : ∀ k, p k ∈ range (algebraMap S ℂ)) (f : MvPolynomial (κ ⊕ κ') K) :
    ∃ g : MvPolynomial κ' S, ∀ y, aeval y g = aeval (Sum.elim p y) f := by
  induction f using MvPolynomial.induction_on with
  | C x => exact (h x).elim fun z e => ⟨C z, fun y => by rw [aeval_C, aeval_C, e]⟩
  | add p q u v => exact u.elim fun f u => v.elim fun g v => ⟨f + g, fun y => by rw [map_add, map_add, u, v]⟩
  | mul_X q k u =>
    obtain ⟨g, u⟩ := u
    rcases k with k | k
    · exact (hp k).elim fun z e => ⟨g * C z, fun y => by rw [map_mul, map_mul, u, aeval_C, aeval_X, e]; rfl⟩
    · exact ⟨g * X k, fun y => by rw [map_mul, map_mul, u, aeval_X, aeval_X]; rfl⟩

theorem polynomial_rings_eq_of_mvpoly_poly_lem_692 {S κ : Type} [Field S] [Algebra S ℂ] {b : ℕ} {γ : ℂ → κ → ℂ} {i : Fin b → κ} {B : Set ℂ} {t₀ : ℂ}
    (r : ∀ P : MvPolynomial (Fin b) ℂ, (∀ t ∈ B, eval (fun a => γ t (i a)) P = 0) → P = 0)
    (g : ∀ f : MvPolynomial κ S, aeval (γ t₀) f = 0 → ∀ t ∈ B, aeval (γ t) f = 0) :
    AlgebraicIndependent S fun k => γ t₀ (i k) := algebraicIndependent_iff.2 fun P u =>
  map_injective (algebraMap S ℂ) (algebraMap S ℂ).injective ((r _ fun x y => by
    rw [eval_map, ← aeval_def]
    exact (aeval_rename i (γ x) P).symm.trans (g _ ((aeval_rename i (γ t₀) P).trans u) x y)).trans (map_zero _).symm)

theorem mvpoly_poly_eq_lem_130 {K σ ν : Type} [CommRing K] [Algebra K ℂ] (f : MvPolynomial (σ ⊕ ν) K) (y : ν → K) :
    ∃ g : MvPolynomial (σ ⊕ ν) K, ∀ (x : σ → ℂ) y', aeval (Sum.elim x y') g = aeval (Sum.elim x fun k => algebraMap K ℂ (y k)) f :=
  ⟨aeval (Sum.elim (fun k => X (.inl k)) fun k => C (y k)) f, fun x y' => AlgHom.congr_fun (algHom_ext
    (f := (aeval (Sum.elim x y')).comp (aeval (Sum.elim (fun k => X (.inl k)) fun k => C (y k)))) fun k => by cases k <;> simp) f⟩

theorem artin_galois_prop_of_mvpoly_poly_lem_24 {K σ κ ν : Type} [Field K] [Infinite K] [Algebra K ℂ] {z : σ → ℂ} (e : κ → σ) {t : ν → ℂ}
    (h : ∀ f : MvPolynomial (σ ⊕ ν) K, aeval (Sum.elim z t) f = 0 → ∀ y : ν → K,
      aeval (Sum.elim z fun k => algebraMap K ℂ (y k)) f = 0) :
    AlgebraicIndependent (IntermediateField.adjoin K (range (z ∘ e))) t := by
  refine IntermediateField.algebraicIndependent_adjoin_iff.2 (algebraicIndependent_iff.2 fun P u => ?_)
  obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (σ ⊕ ν) K, ∀ y, aeval (Sum.elim z y) f = aeval y P := by
    clear u
    induction P using MvPolynomial.induction_on with
    | C x =>
      obtain ⟨f, hf⟩ := (Algebra.adjoin_range_eq_range_aeval K _).le x.2
      exact ⟨rename (Sum.inl ∘ e) f, fun y => (aeval_rename (Sum.inl ∘ e) (Sum.elim z y) f).trans (hf.trans (aeval_C y x).symm)⟩
    | add p q hp hq => exact hp.elim fun f u => hq.elim fun g v => ⟨f + g, fun y => by rw [map_add, map_add, u, v]⟩
    | mul_X p k hp => exact hp.elim fun f u => ⟨f * X (.inr k), fun y => by rw [map_mul, map_mul, u, aeval_X, aeval_X]; rfl⟩
  refine map_injective (algebraMap _ ℂ) Subtype.val_injective (funext_set (fun _ => range (algebraMap K ℂ))
    (fun _ => infinite_range_of_injective (algebraMap K ℂ).injective) fun y m => ?_)
  choose y' hy using fun k => m k trivial
  obtain rfl : (fun k => algebraMap K ℂ (y' k)) = y := funext hy
  rw [map_zero, map_zero, eval_map, ← aeval_def, ← hf]
  exact h f ((hf t).trans u) y'

open IntermediateField in
theorem mvpoly_poly_eq_lem_638 {K κ : Type} [Field K] [Algebra K ℂ] {b w : ℕ} {p q : κ → ℂ} {t : Fin w → ℂ} {i : Fin b → κ} {j : Fin (w + 1) → κ}
    {r : ℂ} (abelianHeightsDef_526 : r ≠ 0) (h : ∀ k, q (j k) = p (j k) + (Fin.cons 1 t : Fin (w + 1) → ℂ) k * r)
    (it : AlgebraicIndependent (adjoin K (range p)) t)
    (iq : AlgebraicIndependent (adjoin (adjoin K (range p)) (range t)) fun k => q (i k)) : ∃ y : Fin (b + w) → ℂ,
      AlgebraicIndependent (adjoin K (range p)) y ∧ ∀ i, y i ∈ adjoin K (range p ∪ range q) := by
  refine ⟨_, (it.sumElim_of_tower (by rintro _ ⟨k, rfl⟩; exact ⟨⟨_, subset_adjoin _ _ ⟨k, rfl⟩⟩, rfl⟩) iq).comp _
    finSumFinEquiv.symm.injective, fun k => ?_⟩
  have polynomial_rings_prop_lem_664 := fun k => sub_mem (subset_adjoin K (range p ∪ range q) (Or.inr ⟨j k, rfl⟩)) (subset_adjoin K _ (Or.inl ⟨j k, rfl⟩))
  simp only [h, add_sub_cancel_left] at polynomial_rings_prop_lem_664
  rw [Function.comp_apply]
  rcases finSumFinEquiv.symm k with k | k
  · exact subset_adjoin K _ (Or.inr ⟨i k, rfl⟩)
  · simpa [abelianHeightsDef_526] using div_mem (polynomial_rings_prop_lem_664 k.succ) (polynomial_rings_prop_lem_664 0)

section
variable {ι σ μ Λ κ : Type} [Fintype ι] [Fintype σ] [Fintype μ] [Fintype κ] {K : Subfield ℂ} {Ω : Set (ι → ℂ)}
  {φ : Λ → (ι → ℂ) → σ → ℂ} {absDef_552 : μ → (ι → ℂ) → ι → ℂ} {a : μ → σ → MvPolynomial σ K} {w : ℕ}

variable (a w) in
def IsHasSumEqPred (k : μ) : Derivation K (MvPolynomial (σ ⊕ Fin w) K) (MvPolynomial (σ ⊕ Fin w) K) :=
  mkDerivation K (Sum.elim (fun i => rename Sum.inl (a k i)) 0)

theorem ArtinGaloisNs1910.polynomial_rings_mem_of_has_deriv_deriv_lem (F : ArtinGaloisNs1910 K Ω φ absDef_552 a) (l : Λ) (t : Fin w → ℂ) {β : ℂ → ι → ℂ} {s : ℂ} {c : μ → ℂ} (m : β s ∈ Ω)
    (h : HasDerivAt β (∑ k, c k • absDef_552 k (β s)) s) (f : MvPolynomial (σ ⊕ Fin w) K) :
    HasDerivAt (fun s => aeval (Sum.elim (φ l (β s)) t) f) (∑ k, c k * aeval (Sum.elim (φ l (β s)) t) (IsHasSumEqPred a w k f)) s := by
  refine has_deriv_sum_eq_of_mvpoly_poly_lem (γ := fun s => Sum.elim (φ l (β s)) t) _ c (fun i => ?_) f
  rcases i with i | i
  · refine (hasDerivAt_pi.1 ((F.matrix_linear_eq_lem_6810.1 l _ m).differentiableAt.hasFDerivAt.comp_hasDerivAt s h) i).congr_deriv ?_
    simp [IsHasSumEqPred, F.deriv_sum_eq_of_coeff_lem l _ _ m, aeval_rename]
  · simpa [IsHasSumEqPred] using hasDerivAt_const s (t i)

theorem ArtinGaloisNs1910.cont_has_deriv_mem_of_compact_lem (has_deriv_eq_lem_8 : HasDerivStruct) (F : ArtinGaloisNs1910 K Ω φ absDef_552 a) (e : κ → σ) (j : Fin (w + 1) → κ) {𝔮 : Ideal (MvPolynomial (σ ⊕ Fin w) K)}
    (c : μ → MvPolynomial (σ ⊕ Fin w) K) (d : MvPolynomial (σ ⊕ Fin w) K) (h1 : ∀ f ∈ 𝔮, ∑ k, c k * IsHasSumEqPred a w k f ∈ 𝔮)
    (h2 : ∀ i, ∑ k, c k * IsHasSumEqPred a w k (X (.inl (e (j i)))) -
      d * (Fin.cons 1 fun i => X (.inr i) : Fin (w + 1) → MvPolynomial (σ ⊕ Fin w) K) i ∈ 𝔮) :
    ∃ ArtinGaloisNs2104 : ℕ → MvPolynomial (κ ⊕ κ) K → MvPolynomial (σ ⊕ Fin w) K, ∀ l t, ∀ v ∈ Ω,
      (∀ f ∈ 𝔮, aeval (Sum.elim (φ l v) t) f = 0) → ∃ (β : ℂ → ι → ℂ) (ψ : ℂ → ℂ), β 0 = v ∧ AnalyticAt ℂ β 0 ∧ ψ 0 = 0 ∧
        HasDerivAt ψ (aeval (Sum.elim (φ l v) t) d) 0 ∧ (∀ᶠ s in 𝓝 (0 : ℂ), β s ∈ Ω ∧
          (∀ f ∈ 𝔮, aeval (Sum.elim (φ l (β s)) t) f = 0) ∧
            ∀ i, φ l (β s) (e (j i)) = φ l v (e (j i)) + (Fin.cons 1 t : Fin (w + 1) → ℂ) i * ψ s) ∧
        ∀ f, (∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim (φ l v ∘ e) (φ l (β s) ∘ e)) f = 0) ↔
          ∀ k, aeval (Sum.elim (φ l v) t) (ArtinGaloisNs2104 k f) = 0 := by
  obtain ⟨Δ, hΔ⟩ := sum_eq_lem_2574 c (IsHasSumEqPred a w)
  let Δ' : Derivation K (MvPolynomial ((σ ⊕ Fin w) ⊕ κ) K) (MvPolynomial ((σ ⊕ Fin w) ⊕ κ) K) :=
    mkDerivation K (Sum.elim (fun i => rename Sum.inl (Δ (X i))) 0)
  refine ⟨fun k f => rename (Sum.elim id (Sum.inl ∘ e)) (Δ'^[k] (rename (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl ∘ e)) f)),
    fun l t v core_arithmetic_eq_lem_15176 z => ?_⟩
  obtain ⟨β, rfl, mvpoly_poly_eq_lem_1986⟩ := has_deriv_eq_lem_8 ι (fun v => ∑ k, aeval (Sum.elim (φ l v) t) (c k) • absDef_552 k v) v
    (Finset.analyticAt_fun_sum _ fun k _ => (mvpoly_poly_analytic_eq_lem (γ := fun v => Sum.elim (φ l v) t) (fun i => by
      cases i; exacts [analyticAt_pi_iff.1 (F.matrix_linear_eq_lem_6810.1 l v core_arithmetic_eq_lem_15176) _, analyticAt_const]) _).smul (F.matrix_linear_eq_lem_6810.2 k v core_arithmetic_eq_lem_15176))
  have matrix_linear_eq_lem_6810 : AnalyticAt ℂ β 0 := Complex.analyticAt_iff_eventually_differentiableAt.2 (mvpoly_poly_eq_lem_1986.mono fun _ u => u.differentiableAt)
  have m : ∀ᶠ s in 𝓝 (0 : ℂ), β s ∈ Ω := matrix_linear_eq_lem_6810.continuousAt.eventually (F.op.mem_nhds core_arithmetic_eq_lem_15176)
  have polynomial_rings_eq_lem_4406 : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ i, HasDerivAt (fun s => Sum.elim (φ l (β s)) t i)
      (aeval (Sum.elim (φ l (β s)) t) (Δ (X i))) s := (mvpoly_poly_eq_lem_1986.and m).mono fun s u i => by
    simpa only [aeval_X, hΔ, map_sum, map_mul] using F.polynomial_rings_mem_of_has_deriv_deriv_lem l t u.2 u.1 (X i)
  have polynomial_rings_eq_lem_3516 := (complex_analytic_eventually_of_mvpoly_poly_lem_4 𝔮 (z := fun s (_ : Unit) => Sum.elim (φ l (β s)) t) fun f u => ((mvpoly_poly_ideal_eq_zero_lem_10 Δ polynomial_rings_eq_lem_4406 f).2 fun k =>
    z _ (Function.Iterate.rec (· ∈ 𝔮) u (fun f v => (hΔ f).symm ▸ h1 f v) k)).mono fun _ v _ => v).mono fun _ v => v ()
  have polynomial_rings_exists_lem_690 : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ i, HasDerivAt (fun s => φ l (β s) (e (j i)))
      (aeval (Sum.elim (φ l (β s)) t) d * (Fin.cons 1 t : Fin (w + 1) → ℂ) i) s := (polynomial_rings_eq_lem_4406.and polynomial_rings_eq_lem_3516).mono fun s u i => by
    refine (u.1 (.inl _)).congr_deriv ?_
    have := u.2 _ (h2 i)
    rw [map_sub, sub_eq_zero, ← hΔ, map_mul] at this
    exact this.trans (congrArg _ (Fin.cases (map_one _) (fun i => aeval_X _ _) i))
  refine ⟨β, fun s => φ l (β s) (e (j 0)) - φ l (β 0) (e (j 0)), rfl, matrix_linear_eq_lem_6810, sub_self _,
    ((polynomial_rings_exists_lem_690.self_of_nhds 0).sub_const _).congr_deriv (mul_one _), m.and (polynomial_rings_eq_lem_3516.and (eventually_all.2 fun i => ?_)), fun f => ?_⟩
  · obtain ⟨r, abelianHeightsDef_526, hr⟩ := Metric.eventually_nhds_iff_ball.1 polynomial_rings_exists_lem_690
    have u := fun s hs => ((hr s hs i).fun_sub ((hr s hs 0).const_mul ((Fin.cons 1 t : Fin (w + 1) → ℂ) i)))
    filter_upwards [Metric.ball_mem_nhds 0 abelianHeightsDef_526] with s hs
    linear_combination Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 r).isPreconnected
      (fun s hs => (u s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (u s hs).deriv.trans (by simp [mul_comm])) hs (Metric.mem_ball_self abelianHeightsDef_526)
  · have := mvpoly_poly_ideal_eq_zero_lem_10 (γ := fun s => Sum.elim (Sum.elim (φ l (β s)) t) (φ l (β 0) ∘ e)) Δ' (polynomial_rings_eq_lem_4406.mono fun s u i => by
      rcases i with i | i
      · simpa [Δ', aeval_rename] using u i
      · simpa [Δ'] using hasDerivAt_const s (φ l (β 0) (e i))) (rename (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl ∘ e)) f)
    simp only [aeval_rename, Sum.comp_elim] at this ⊢
    exact this
end

theorem mvpoly_poly_ideal_eq_lem_148 : IsArtinGaloisEqPred148 := by
  intro aut has_deriv_eq_lem_8 fd ι σ μ Λ κ _ _ _ _ K Ω φ absDef_552 a e w j 𝒰 l s 𝓔 IsTensorLiouvilleLePred h_mvpoly_poly_hyp_122 F H
  classical
  let 𝔮 : Ideal (MvPolynomial (σ ⊕ Fin w) K) :=
    { carrier := {f | ∀ᶠ n in (𝒰 : Filter ℕ), ∀ᶠ τ in 𝓝 0, ∀ t, aeval (Sum.elim (φ (l n) (s n τ)) t) f = 0}
      zero_mem' := .of_forall fun _ => .of_forall fun _ _ => map_zero _
      add_mem' := fun u v => (u.and v).mono fun _ x => (x.1.and x.2).mono fun _ y t => by rw [map_add, y.1, y.2, add_zero]
      smul_mem' := fun c f u => u.mono fun _ x => x.mono fun _ y t => by rw [smul_eq_mul, map_mul, y, mul_zero] }
  have h_step_hyp_61992 : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ᶠ τ in 𝓝 0, AnalyticAt ℂ (s n) τ ∧ s n τ ∈ Ω := H.mono fun n u =>
    u.1.eventually_analyticAt.and (u.1.continuousAt.eventually (F.op.mem_nhds u.2.1))
  have pr : 𝔮.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun u => u.exists.elim fun _ v =>
    one_ne_zero ((map_one _).symm.trans (v.self_of_nhds 0)), fun {f g} u => Ultrafilter.eventually_or.1
      ((u.and h_step_hyp_61992).mono fun n v => by
        obtain ⟨r, abelianHeightsDef_526, hr⟩ := Metric.eventually_nhds_iff_ball.1 (v.1.and v.2)
        have matrix_linear_eq_lem_6810 : ∀ f : MvPolynomial (σ ⊕ Fin w) K, AnalyticOnNhd ℂ (fun p : (Fin (w + 1) → ℂ) × (Fin w → ℂ) =>
            aeval (Sum.elim (φ (l n) (s n p.1)) p.2) f) (Metric.ball 0 r ×ˢ univ) := fun f p hp => mvpoly_poly_analytic_eq_lem (fun i => by
          cases i
          exacts [analyticAt_pi_iff.1 (((F.matrix_linear_eq_lem_6810.1 _ _ (hr _ hp.1).2.2).comp (hr _ hp.1).2.1).comp analyticAt_fst) _,
            analyticAt_pi_iff.1 analyticAt_snd _]) f
        exact (matrix_linear_mem_lem_1716 (Metric.isOpen_ball.prod isOpen_univ) ((convex_ball 0 r).isPreconnected.prod isPreconnected_univ)
          (matrix_linear_eq_lem_6810 f) (matrix_linear_eq_lem_6810 g) fun p hp => (map_mul _ _ _).symm.trans ((hr _ hp.1).1 _)).imp
          (fun x => mem_of_superset (Metric.ball_mem_nhds 0 abelianHeightsDef_526) fun τ y t => x (τ, t) ⟨y, trivial⟩)
          fun x => mem_of_superset (Metric.ball_mem_nhds 0 abelianHeightsDef_526) fun τ y t => x (τ, t) ⟨y, trivial⟩)⟩
  have IsConvexMeasureExistsPred82 : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ᶠ τ in 𝓝 0, ∀ t, ∀ f ∈ 𝔮, aeval (Sum.elim (φ (l n) (s n τ)) t) f = 0 :=
    complex_analytic_eventually_of_mvpoly_poly_lem_4 𝔮 (F := (𝒰 : Filter ℕ).curry (𝓝 0)) (z := fun p t => Sum.elim (φ (l p.1) (s p.1 p.2)) t) fun _ u => u
  obtain ⟨r, G, hG⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian 𝔮)
  have mG : ∀ i, G i ∈ 𝔮 := fun i => hG.le (Submodule.subset_span ⟨i, rfl⟩)
  choose π hπ using Ideal.Quotient.mk_surjective (I := 𝔮)
  obtain ⟨d, c, d0, hc⟩ := sum_exists_lem_206 (fun k i => Ideal.Quotient.mk 𝔮 (IsHasSumEqPred a w k (Sum.elim G (fun i => X (.inl (e (j i)))) i)))
    (fun i => Ideal.Quotient.mk 𝔮 (Sum.elim 0 (Fin.cons 1 fun i => X (.inr i) : Fin (w + 1) → _) i)) fun ρ h => by
      obtain ⟨ρ, rfl⟩ : ∃ ρ' : Fin r ⊕ Fin (w + 1) → MvPolynomial (σ ⊕ Fin w) K, ρ = fun i => Ideal.Quotient.mk 𝔮 (ρ' i) :=
        ⟨fun i => π (ρ i), funext fun i => (hπ _).symm⟩
      simp only [← map_mul, ← map_sum, Ideal.Quotient.eq_zero_iff_mem] at h ⊢
      filter_upwards [H, h_step_hyp_61992, IsConvexMeasureExistsPred82] with n u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84
      filter_upwards [u1.2.2.eventually_nhds, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84.eventually_nhds] with τ v1 v2 v3 t
      have ln : HasDerivAt (fun x : ℂ => τ + x • (Fin.cons 1 t : Fin (w + 1) → ℂ)) (Fin.cons 1 t) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Fin.cons 1 t : Fin (w + 1) → ℂ)).const_add τ
      have e0 : τ + (0 : ℂ) • (Fin.cons 1 t : Fin (w + 1) → ℂ) = τ := by simp
      have mkPlacedTensor := ln.continuousAt.tendsto
      obtain ⟨x, hx⟩ := F.span _ v2.2 (fderiv ℂ (s n) τ (Fin.cons 1 t))
      have IsNormLePred22 := F.polynomial_rings_mem_of_has_deriv_deriv_lem (l n) t (β := fun x : ℂ => s n (τ + x • (Fin.cons 1 t : Fin (w + 1) → ℂ))) (s := 0) (c := x)
        (by rw [e0]; exact v2.2) (by
          rw [e0, ← hx]; exact v2.1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ln e0.symm)
      rw [e0] at mkPlacedTensor IsNormLePred22
      have k : ∀ i, aeval (Sum.elim (φ (l n) (s n τ)) t) (Sum.elim 0 (Fin.cons 1 fun i => X (.inr i) : Fin (w + 1) →
          MvPolynomial (σ ⊕ Fin w) K) i) = ∑ k, x k * aeval (Sum.elim (φ (l n) (s n τ)) t)
            (IsHasSumEqPred a w k (Sum.elim G (fun i => X (.inl (e (j i)))) i)) := by
        rintro (i | i)
        · exact (map_zero _).trans (((hasDerivAt_const 0 0).congr_of_eventuallyEq
            ((mkPlacedTensor.eventually v3).mono fun _ y => y t _ (mG i))).unique (IsNormLePred22 _))
        · exact Eq.trans (by induction i using Fin.cases; exacts [map_one _, aeval_X _ _]) ((IsNormLePred22 (X (.inl (e (j i))))).unique
            (((hasDerivAt_pi.1 ln i).const_add _).congr_of_eventuallyEq ((mkPlacedTensor.eventually v1).mono fun _ y => (aeval_X _ _).trans (y.2 i)))).symm
      simp only [map_sum, map_mul, k, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have := v3.self_of_nhds t _ (h k)
      simp only [map_sum, map_mul] at this
      simp only [mul_left_comm _ (x k), ← Finset.mul_sum, this, mul_zero]
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
  obtain ⟨c, rfl⟩ : ∃ c' : μ → MvPolynomial (σ ⊕ Fin w) K, c = fun i => Ideal.Quotient.mk 𝔮 (c' i) :=
    ⟨fun i => π (c i), funext fun i => (hπ _).symm⟩
  simp only [← map_mul, ← map_sum, Ideal.Quotient.eq] at hc
  obtain ⟨ArtinGaloisNs2104, fl⟩ := F.cont_has_deriv_mem_of_compact_lem has_deriv_eq_lem_8 e j (𝔮 := 𝔮) c d (fun f u => by
    rw [← hG] at u
    induction u using Submodule.span_induction with
    | mem _ u => obtain ⟨i, rfl⟩ := u; simpa using hc (.inl i)
    | zero => simp
    | add f g _ _ u v => simpa only [map_add, mul_add, Finset.sum_add_distrib] using add_mem u v
    | smul x f m u =>
      have : ∑ k, c k * IsHasSumEqPred a w k (x • f) = x * ∑ k, c k * IsHasSumEqPred a w k f + (∑ k, c k * IsHasSumEqPred a w k x) * f := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
      exact this ▸ add_mem (𝔮.mul_mem_left _ u) (𝔮.mul_mem_left _ (hG.le m))) fun i => hc (.inr i)
  obtain ⟨ε, hε⟩ := IsCoreArithmeticEqPred10 aut K IsTensorLiouvilleLePred (MvPolynomial (σ ⊕ Fin w) K ⧸ 𝔮)
  obtain ⟨z, t, submoduleZmodDef_2⟩ : ∃ (z : σ → ℂ) (t : Fin w → ℂ), ∀ f, aeval (Sum.elim z t) f = 0 ↔ f ∈ 𝔮 :=
    ⟨fun i => ε (Ideal.Quotient.mk 𝔮 (X (.inl i))), fun i => ε (Ideal.Quotient.mk 𝔮 (X (.inr i))), fun f => by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← map_eq_zero_iff ε hε]
      exact Eq.congr_left (AlgHom.congr_fun (algHom_ext (g := ε.comp (Ideal.Quotient.mkₐ K 𝔮)) fun i => by
        cases i <;> exact aeval_X _ _) f)⟩
  have combinatoricsGraphDef_88 : ∀ (x : σ → ℂ) (y : Fin w → ℂ) (f : MvPolynomial σ K), aeval (Sum.elim x y) (rename Sum.inl f) = aeval x f :=
    fun x y f => aeval_rename _ _ _
  obtain ⟨l₀, v, core_arithmetic_eq_lem_15176, rfl⟩ := F.combinatorics_graph_eq_lem_462 z fun f u => (combinatoricsGraphDef_88 z t f).symm.trans ((submoduleZmodDef_2 _).2
    (h_step_hyp_61992.mono fun n x => x.mono fun τ y t => (combinatoricsGraphDef_88 _ _ _).trans (u _ _ y.2)))
  have core_arithmetic_eq_lem_15772 : ∀ f ∈ 𝓔, rename Sum.inl f ∈ 𝔮 := fun f u => H.mono fun n x => x.2.2.mono fun τ y t => (combinatoricsGraphDef_88 _ _ _).trans (y.1 f u)
  obtain ⟨β, ψ, rfl, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := fl l₀ t v core_arithmetic_eq_lem_15176 fun f => (submoduleZmodDef_2 f).2
  obtain ⟨ρ, IsCoreArithmeticExistsPred468, hρ⟩ := Metric.eventually_nhds_iff_ball.1 (mvpoly_poly_eq_lem_1986.eventually_analyticAt.and polynomial_rings_exists_lem_690)
  have sc : ∀ x ∈ Metric.ball (0 : ℂ) 1, ρ * x ∈ Metric.ball (0 : ℂ) ρ := fun x u => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg IsCoreArithmeticExistsPred468.le]
    exact mul_lt_of_lt_one_right IsCoreArithmeticExistsPred468 (mem_ball_zero_iff.1 u)
  have matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ (fun x : ℂ => β (ρ * x)) (Metric.ball 0 1) := fun x u =>
    AnalyticAt.comp (f := fun x : ℂ => ρ * x) (hρ _ (sc x u)).1 (analyticAt_const.mul analyticAt_id)
  have matrixLinearDef_962 : ∀ {p : ℂ → Prop}, (∀ x ∈ Metric.ball (0 : ℂ) 1, p (ρ * x)) → ∀ᶠ x in 𝓝 (0 : ℂ), p x := fun {p} u =>
    mem_of_superset (Metric.ball_mem_nhds 0 IsCoreArithmeticExistsPred468) fun x y => by
      have := u (x / ρ) (by
        rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg IsCoreArithmeticExistsPred468.le, div_lt_one IsCoreArithmeticExistsPred468]
        exact mem_ball_zero_iff.1 y)
      rwa [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 IsCoreArithmeticExistsPred468.ne')] at this
  obtain ⟨b, i, r1, r2⟩ := artinGaloisDef_56 fun x => φ l₀ (β (ρ * x)) ∘ e
  let E := IntermediateField.adjoin K (range (φ l₀ (β 0) ∘ e))
  have : Countable E := card_le_of_mvpoly_poly_lem_20 K (countable_range _)
  let S := IntermediateField.adjoin E (range t)
  have : Countable S := card_le_of_mvpoly_poly_lem_20 E (countable_range _)
  have : Countable (MvPolynomial κ S) := Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  obtain ⟨t₀, h₀, matrixLinearDef_936⟩ := mvpoly_poly_coeff_eq_zero_lem_46 (fun (f : MvPolynomial κ S) x => aeval (φ l₀ (β (ρ * x)) ∘ e) f) fun f x u =>
    mvpoly_poly_analytic_eq_lem (fun k => analyticAt_pi_iff.1 ((F.matrix_linear_eq_lem_6810.1 l₀ _ (hρ _ (sc x u)).2.1).comp (f := fun x : ℂ => β (ρ * x)) (matrix_linear_eq_lem_6810 x u)) _) f
  have g1 : ∀ f : MvPolynomial (κ ⊕ κ) K, aeval (Sum.elim (φ l₀ (β 0) ∘ e) (φ l₀ (β (ρ * t₀)) ∘ e)) f = 0 →
      ∀ᶠ x in 𝓝 (0 : ℂ), aeval (Sum.elim (φ l₀ (β 0) ∘ e) (φ l₀ (β x) ∘ e)) f = 0 := fun f u => by
    obtain ⟨g, ev⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_288 (S := S) (φ l₀ (β 0) ∘ e) (fun x => ⟨algebraMap E S (algebraMap K E x), rfl⟩)
      (fun k => ⟨algebraMap E S ⟨_, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩, rfl⟩) f
    exact matrixLinearDef_962 fun x y => (ev _).symm.trans (matrixLinearDef_936 _ ((ev _).trans u) x y)
  have polynomial_rings_eq_lem_1186 : ψ (ρ * t₀) ≠ 0 := fun u => d0 (Ideal.Quotient.eq_zero_iff_mem.2 ((submoduleZmodDef_2 d).1 (polynomial_rings_eq_lem_3516.unique
    ((hasDerivAt_const 0 0).congr_of_eventuallyEq (((g1 (X (.inr (j 0)) - X (.inl (j 0))) (by
      simp [(hρ _ (sc _ h₀)).2.2.2 0, u])).and polynomial_rings_exists_lem_690).mono fun x y => by simpa [y.2.2.2 0] using y.1)))))
  have it : AlgebraicIndependent E t := artin_galois_prop_of_mvpoly_poly_lem_24 e fun f u y => (mvpoly_poly_eq_lem_130 f y).elim fun g artin_galois_le_lem_2234 => (artin_galois_le_lem_2234 _ t).symm.trans
    ((submoduleZmodDef_2 g).2 (((submoduleZmodDef_2 f).1 u).mono fun n x => x.mono fun τ x y' => (artin_galois_le_lem_2234 _ y').trans (x _)))
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := mvpoly_poly_eq_lem_638 (K := K) (p := φ l₀ (β 0) ∘ e) (q := φ l₀ (β (ρ * t₀)) ∘ e) (i := i) (j := j) polynomial_rings_eq_lem_1186
    (hρ _ (sc _ h₀)).2.2.2 it (polynomial_rings_eq_of_mvpoly_poly_lem_692 (S := S) (γ := fun x => φ l₀ (β (ρ * x)) ∘ e) (i := i) (t₀ := t₀) r2 matrixLinearDef_936)
  obtain ⟨D, CoreArithmeticNs646, hD⟩ := fd κ K _ _ _ y h_mvpoly_poly_hyp_122 core_arithmetic_le_lem_1694 y2
  refine ⟨l₀, fun x => β (ρ * x), t₀, h₀, matrix_linear_eq_lem_6810, fun u => polynomial_rings_eq_lem_1186 ?_, fun x u => ⟨(hρ _ (sc x u)).2.1, fun f y =>
    (combinatoricsGraphDef_88 _ t f).symm.trans ((hρ _ (sc x u)).2.2.1 _ (core_arithmetic_eq_lem_15772 f y))⟩, b, r1, ?_⟩
  · have := (hρ _ (sc _ h₀)).2.2.2 0
    simp only [mul_zero] at u
    simpa [show φ l₀ (β (ρ * t₀)) (e (j 0)) = φ l₀ (β 0) (e (j 0)) from congrFun u (j 0)] using this
  simp only [mul_zero]
  filter_upwards [h_step_hyp_61992, IsConvexMeasureExistsPred82, Ultrafilter.eventually_not.2 (show d * rename (Sum.inl ∘ e) D ∉ 𝔮 from fun u => (pr.mem_or_mem u).elim
    (fun u => d0 (Ideal.Quotient.eq_zero_iff_mem.2 u)) fun u => CoreArithmeticNs646
      ((aeval_rename (Sum.inl ∘ e) (Sum.elim (φ l₀ (β 0)) t) D).symm.trans ((submoduleZmodDef_2 _).2 u)))]
    with n u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84
  refine ((not_eventually.1 wittMvpolyPolyDef_84).and_eventually (u1.and core_arithmetic_eq_lem_20322)).mono fun τ v => ?_
  obtain ⟨t₁, v0⟩ := not_forall.1 v.1
  rw [map_mul, mul_eq_zero, not_or, aeval_rename] at v0
  refine ⟨{q | IsMvpolyPolyEqZeroPred14 K _ (Sum.elim (φ (l n) (s n τ) ∘ e) q)}, Subset.antisymm (fun q y f x => ?_)
    (fun q y f x => x q y), fun q y => ⟨y, hD _ q v0.2 y⟩, fun O o g hg => polynomial_rings_exists_of_prime_lem (d := fun t =>
      aeval (Sum.elim (φ (l n) (s n τ)) t) d) (fun t _ => mvpoly_poly_analytic_eq_lem (fun k => by
        cases k; exacts [analyticAt_const, analyticAt_pi_iff.1 analyticAt_id _]) d) ⟨t₁, v0.1⟩
      (fun k => φ (l n) (s n τ) (e (j k))) g fun t' => ?_⟩
  · obtain ⟨g, ev⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_288 (K := K) (S := ℂ) (φ (l n) (s n τ) ∘ e) (fun x => ⟨_, rfl⟩) (fun k => ⟨_, rfl⟩) f
    exact (ev q).symm.trans (y _ fun q' m => (ev q').trans (m f x))
  obtain ⟨β', ψ', c0, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290⟩ := fl (l n) t' _ v.2.1.2 (v.2.2 t')
  refine ⟨ψ', c2, matrix_linear_eq_lem_12938, ?_⟩
  filter_upwards [combinatoricsGraphDef_634, c1.continuousAt.eventually (c0.symm ▸ o), complex_analytic_eventually_of_mvpoly_poly_lem_4 (RingHom.ker (aeval (Sum.elim (φ l₀ (β 0) ∘ e)
    (φ l₀ (β (ρ * t₀)) ∘ e)) : MvPolynomial (κ ⊕ κ) K →ₐ[K] ℂ)) (z := fun x (_ : Unit) =>
      Sum.elim (φ (l n) (s n τ) ∘ e) (φ (l n) (β' x) ∘ e)) fun f m => ((combinatoricsGraphDef_290 f).2 fun k =>
        v.2.2 t' _ ((submoduleZmodDef_2 _).1 ((core_arithmetic_le_lem_4402 f).1 (g1 f m) k))).mono fun _ y _ => y] with x core_arithmetic_le_lem_1694 y2 h_val_hyp_172
  exact (congrArg (aeval · g) (funext core_arithmetic_le_lem_1694.2.2).symm).trans
    (hg _ y2 (fun f m => (combinatoricsGraphDef_88 _ t' f).symm.trans (core_arithmetic_le_lem_1694.2.1 _ (core_arithmetic_eq_lem_15772 f m))) (h_val_hyp_172 ()))

end PureShimura.G
