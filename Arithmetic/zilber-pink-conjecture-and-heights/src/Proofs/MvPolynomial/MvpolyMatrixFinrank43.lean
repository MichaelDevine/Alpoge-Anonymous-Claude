import Proofs.MvPolynomial.MvpolyMatrixFinrank29

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.C
open Matrix Complex aux_sym_9078 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}
open Finsupp (degree mapDomain)

theorem aux_lem_1487 {σ : Type} (K : Subfield ℂ) (β : σ →₀ ℕ) : Over K (monomial β 1) :=
  aux_iff_lem_10.2 ⟨monomial β 1, by simp⟩
theorem subset_of_subfield_complex_lem {A κ ι : Type} (θ : A → κ → ℂ) {α : ι → κ →₀ ℕ} {N : ℕ} (h : ∀ i, degree (α i) = N) (K : Subfield ℂ) :
    F.mvpolyComplexCoeffDef_14 (fun T => aux_sym_176 α (θ T)) K ⊆ F.mvpolyComplexCoeffDef_14 θ K := by
  rintro _ ⟨k, P, a, b, rfl⟩
  exact ⟨_, bind₁ (fun i => monomial (α i) 1) P, a.aeval _ fun i => isHomogeneous_monomial _ (h i),
    of_mvpoly_subfield_lem_8 b _ fun i => aux_lem_1487 K _, funext fun T => by simp only [eval_eq_lem_132, eval_eq_of_complex_lem_14, one_mul]; rfl⟩
theorem mem_of_subfield_complex_lem_4 {κ ι : Type} {α : ι → κ →₀ ℕ} {N : ℕ} (h : ∀ i, degree (α i) = N) {K : Subfield ℂ} {x : κ → ℂ}
    (x0 : x ≠ 0) (m : ∀ c₀ c, x c / x c₀ ∈ K) (i₀ i : ι) : aux_sym_176 α x i / aux_sym_176 α x i₀ ∈ K := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 x0
  rw [aux_lem_30461 (aux_lem_7989 h (x := fun k => x k / x c) ⟨x c, hc, funext fun k => (mul_div_cancel₀ _ hc).symm⟩)]
  exact div_mem (prod_mem fun k _ => pow_mem (m c k) _) (prod_mem fun k _ => pow_mem (m c k) _)
theorem aux_eq_lem_16590 (D : AuxNs462 g r M 𝔲) : ∃ N, ∀ i, degree (D.α i) = N := by
  rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
  exacts [⟨0, isEmptyElim⟩, ⟨_, fun j => (D.hom j i).1⟩]
open Classical in
theorem aux_sym_4106 {H ι : Type} [Monoid H] (s : Finset ι) (a : ι → ℂ) (ψ : ι → H →* ℂ) (h : ∀ x, ∑ i ∈ s, a i * ψ i x = 0)
    (f) (hf : f ∈ s.image ψ) : ∑ i ∈ s with ψ i = f, a i = 0 :=
  linearIndependent_iff'.1 (linearIndependent_monoidHom H ℂ) _ (fun f => ∑ i ∈ s with ψ i = f, a i) (funext fun x => by
    rw [Finset.sum_apply, Pi.zero_apply, ← h x, ← Finset.sum_fiberwise_of_maps_to fun i => Finset.mem_image_of_mem ψ]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]) f hf
def aux_sym_18 (𝔲 : Sub r) (β : aux_sym_3063 g r M →₀ ℕ) : Multiplicative (aux_sym_9204 ℂ 𝔲) →* ℂ where
  toFun S := ex (aux_decl_439 β S.toAdd.1)
  map_one' := (congrArg ex (map_zero _)).trans aux_eq_lem_5043
  map_mul' _ _ := (congrArg ex (map_add _ _ _)).trans (aux_lem_32162 _ _)
theorem aux_lem_15053 {β β' : aux_sym_3063 g r M →₀ ℕ} (d : degree β = degree β') (h : aux_sym_18 𝔲 β = aux_sym_18 𝔲 β') : sumDef_207 𝔲 β β' :=
  aux_iff_lem_1686.2 ⟨d, fun S m => by_contra fun n => by
    obtain ⟨k, hk⟩ := aux_eq_lem_10596 (DFunLike.congr_fun h (.ofAdd ⟨_, Submodule.subset_span
      ⟨_, 𝔲.smul_mem (aux_sym_7043 β S - aux_sym_7043 β' S)⁻¹ m, rfl⟩⟩))
    simp only [toAdd_ofAdd, aux_sym_2471, ← aux_eq_lem_10197, map_smul, smul_eq_mul] at hk
    rw [← Rat.cast_sub, ← sub_div, ← mul_sub, inv_mul_cancel₀ (sub_ne_zero.2 n)] at hk
    have : (1 : ℚ) = 2 * k := by
      have : (1 / 2 : ℚ) = k := by exact_mod_cast hk
      linarith
    norm_cast at this
    omega⟩
theorem eq_zero_of_mvpoly_subfield_lem {σ τ : Type} {K : Subfield ℂ} {b : σ → ℂ} (hb : AlgebraicIndependent K b) {R : MvPolynomial (τ ⊕ σ) ℂ}
    (o : Over K R) (h : ∀ t : τ → ℂ, (∀ i, t i ≠ 0) → eval (Sum.elim t b) R = 0) : R = 0 := by
  obtain ⟨Q, rfl⟩ := aux_iff_lem_10.1 o
  let Φ : MvPolynomial (τ ⊕ σ) K →+* MvPolynomial τ (MvPolynomial σ K) :=
    eval₂Hom (RingHom.comp C C) (Sum.elim X fun i => C (X i))
  have e1 : (eval₂Hom (rename (R := K) Sum.inr).toRingHom fun i => X (Sum.inl i)).comp Φ = RingHom.id _ :=
    ringHom_ext (fun a => by simp [Φ]) (by rintro (i | i) <;> simp [Φ])
  have e2 : ∀ t, ((eval t).comp (map (aeval b).toRingHom)).comp Φ = (eval (Sum.elim t b)).comp (map K.subtype) :=
    fun t => ringHom_ext (fun a => by simp [Φ]; rfl) (by rintro (i | i) <;> simp [Φ])
  have : Φ Q = 0 := map_injective (aeval b).toRingHom hb (by
    rw [map_zero]
    exact funext_set (fun _ => {0}ᶜ) (fun _ => (Set.finite_singleton _).infinite_compl) fun t ht =>
      (RingHom.congr_fun (e2 t) Q).trans ((h t fun i => ht i trivial).trans (map_zero _).symm))
  rw [show Q = 0 from (RingHom.congr_fun e1 Q).symm.trans (by rw [RingHom.comp_apply, this, map_zero]), map_zero]
theorem option_ne_zero_lem {κ ι : Type} [Fintype ι] (A B : ι → κ →₀ ℕ) (h : ∀ i, degree (A i) = degree (B i)) :
    ∃ (α : Option ι → κ →₀ ℕ) (N : ℕ), (∀ i, degree (α i) = N) ∧ ∀ x, (∀ i, aux_sym_1403 x (B i) ≠ 0) →
      aux_sym_176 α x none ≠ 0 ∧ ∀ i, aux_sym_176 α x (some i) / aux_sym_176 α x none = aux_sym_1403 x (A i) / aux_sym_1403 x (B i) := by
  classical
  refine ⟨fun o => o.elim (∑ i, B i) fun i => A i + ∑ j ∈ Finset.univ.erase i, B j, degree (∑ i, B i), ?_, fun x n =>
    ⟨(sum_prod_eq_of_finset_lem_2 _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun i _ => n i), fun i => ?_⟩⟩
  · rintro (_ | i)
    · rfl
    · change degree (_ + _) = _
      rw [map_add, h, ← map_add, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  · change aux_sym_1403 x (_ + _) / aux_sym_1403 x (∑ i, B i) = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), aux_eq_lem_2507, aux_eq_lem_2507,
      mul_div_mul_right _ _ ((sum_prod_eq_of_finset_lem_2 _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun i _ => n i))]
theorem of_complex_lem_13 (hR : aux_sym_8642) (K : Subfield ℂ) {n : ℕ} {y : Option (Fin n) → ℂ} (h : y none = 1) : aux_sym_332 K y ≤ n := by
  have c : y none ≠ 0 := h ▸ one_ne_zero
  have aux_sym_3129 : y ≠ 0 := fun e => c (congrFun e _)
  obtain ⟨j, hj⟩ := ((hR _ _ K y y aux_sym_3129 aux_sym_3129).1 none c _).1 le_rfl
  simpa [Nat.lt_succ_iff] using Fintype.card_lt_of_injective_of_notMem j (fun a b e => hj.injective (by simp only [e]))
    (b := none) fun ⟨i, e⟩ => hj.transcendental i (by simpa only [e, div_self c] using isAlgebraic_one)

variable (G : AuxStruct184) (l : aux_sym_3875) (k : aux_sym_6675) (aux_sym_8407 : aux_sym_10729)
include G aux_sym_8407 in
theorem of_finset_lem_339 {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (hg : aux_sym_8606 g M c 𝒯) (b : DetComplexDerivStruct g r M 𝒯) (aux_sym_5615 : auxDef_11148)
    (D : AuxNs462 g r M 𝔲) {W : Set (aux_sym_3628 (g + r))} (h : ∀ T ∈ W, ∃ 𝔥, aux_sym_7570 𝔥 T ∧ aux_sym_179 𝔥 T ⊆ W) : F.mvpolyComplexCoeffDef_7 D.θ F.aux_sym_4014 W := by
  obtain ⟨N, hN⟩ := aux_eq_lem_16590 D
  refine of_complex_continuous_lem_11 G.f.fld_560 (fun i T a => (h T a).elim fun _ a => (matrix_complex_lem_40 aux_sym_8407 a.1.1 _).continuousAt.continuousWithinAt)
    (fun T a => (h T a).elim fun _ a => D.aux_sym_82 a.1.1) fun T a => ?_
  obtain ⟨𝔥, a, s⟩ := h T a
  refine closure_mono (fun x m => ?_) (aux_sym_5615 g r M c 𝒯 hg 𝔥 T a)
  exact ⟨s m.1, mem_of_subfield_complex_lem_4 hN (aux_lem_29386 b m.1.1) m.2⟩

include G l k aux_sym_8407 in
theorem aux_lem_12390 (aux_sym_9404 : aux_sym_7922) (aux_sym_5615 : auxDef_11148) : auxDef_9635 := by
  intro g r M c 𝒯 hg 𝔲 D
  classical
  have b := aux_sym_9404 g r M c 𝒯 hg
  obtain ⟨N, hN⟩ := aux_eq_lem_16590 D
  have d0 : F.mvpolyComplexCoeffDef_7 D.θ F.aux_sym_4014 (aux_sym_10858 g r) :=
    of_finset_lem_339 G aux_sym_8407 hg b aux_sym_5615 D fun T h => ⟨_, ((l.fld_1691 g r).2.2 T h).1, fun _ a => a.1⟩
  have pu : ∀ T ∈ aux_sym_10858 g r, ∀ x ∈ aux_sym_179 (aux_decl_215 g 𝔲) T, aux_sym_5591 (D.θ T) (D.θ x) := fun T h x a =>
    (D.sep T h x a.1).2 (aux_mem_lem_2483 _ a)
  refine ⟨d0, fun K => ⟨subset_of_subfield_complex_lem _ hN K, fun W => ⟨?_, ?_⟩, fun T hT => ?_⟩, fun γ hγ => ?_⟩
  · rintro ⟨𝒮, s, rfl⟩
    exact ⟨⟨𝒮, s.trans (subset_of_subfield_complex_lem _ hN K), rfl⟩, fun T h x a =>
      ⟨a.1, fun f m => (aux_lem_28813 (s m) (pu T h.1 x a)).2 (h.2 f m)⟩⟩
  · rintro ⟨⟨𝒮, s, e⟩, st⟩
    refine ⟨{f ∈ F.mvpolyComplexCoeffDef_14 D.θ K | ∀ x ∈ W, f x = 0}, fun _ h => h.1, Set.Subset.antisymm
      (fun x h => ⟨(e.le h).1, fun f a => a.2 x h⟩) fun x h => e.ge ⟨h.1, fun f hf => ?_⟩⟩
    obtain ⟨m, P, hP, o, rfl⟩ := s hf
    have ev : ∀ y, eval y P = ∑ β ∈ P.support, P.coeff β * aux_sym_1403 y β := fun y => eval_eq _ _
    have aux_sym_2935 : ∀ β ∈ P.support, degree β = m := fun β a => by_contra fun n => mem_support_iff.1 a (hP.coeff_eq_zero n)
    refine (ev _).trans ((Finset.sum_fiberwise_of_maps_to (fun i => Finset.mem_image_of_mem (aux_sym_18 𝔲)) _).symm.trans
      (Finset.sum_eq_zero fun f aux_sym_2417 => ?_))
    obtain ⟨δ, n, n0, hj⟩ := D.gen x h.1 (P.support.filter fun β => aux_sym_18 𝔲 β = f) fun β a β' a' =>
      aux_lem_15053 ((aux_sym_2935 _ (Finset.mem_filter.1 a).1).trans (aux_sym_2935 _ (Finset.mem_filter.1 a').1).symm)
        ((Finset.mem_filter.1 a).2.trans (Finset.mem_filter.1 a').2.symm)
    obtain ⟨i₀, -⟩ := Function.ne_iff.1 (D.aux_sym_82 h.1)
    have : Nonempty (Fin D.n) := ⟨i₀⟩
    choose! j hj using hj
    have e1 : ∀ y, eval (D.θ y) (∑ β ∈ P.support with aux_sym_18 𝔲 β = f, C (P.coeff β) * ∏ i, X (j β i)) =
        (∑ β ∈ P.support with aux_sym_18 𝔲 β = f, P.coeff β * aux_sym_1403 (co M y) β) * aux_sym_1403 (co M y) δ := fun y => by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β a => ?_
      rw [mul_assoc, ← aux_eq_lem_2507, hj β a, sum_prod_eq_of_finset_lem_2, map_mul, eval_C, map_prod]
      simp only [eval_X]; rfl
    refine (mul_eq_zero.1 ((e1 x).symm.trans (h.2 _ ⟨⟨n, _, IsHomogeneous.sum _ _ _ fun β _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ (fun i => X (j β i)) (fun _ => 1) fun i _ => isHomogeneous_X ℂ _) _,
      aux_iff_lem_10.2 ⟨∑ β ∈ P.support with aux_sym_18 𝔲 β = f, C ⟨P.coeff β, o β⟩ * ∏ i, X (j β i), by simp⟩, rfl⟩,
      fun y hy => (e1 y).trans (mul_eq_zero_of_left (aux_sym_4106 _ _ _ (fun S => ?_) f aux_sym_2417) _)⟩))).resolve_right (aux_iff_lem_1413.2 n0)
    rw [← (e.le (st y hy ((aux_lem_8873 l D.symm (e.le hy).1).ge ⟨_, S.toAdd.2, rfl⟩))).2 _ hf, ev]
    exact Finset.sum_congr rfl fun β _ => by
      rw [aux_eq_lem_8435 l aux_sym_8407 (e.le hy).1 (aux_lem_6210 D.symm S.toAdd.2), mul_assoc, mul_comm (aux_sym_1403 _ _)]; rfl
  · have x0 := aux_lem_29386 b hT
    have t0 := D.aux_sym_82 hT
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 t0
    choose cc hcc using (b.off T hT).2
    obtain ⟨Z, aux_sym_5944⟩ := aux_lem_7773 D.symm cc
    replace aux_sym_5944 := aux_sym_5944 T hT hcc
    have up : aux_sym_332 K (co M T) ≤ aux_sym_332 K (D.θ T) + Module.finrank ℚ 𝔲 := by
      let y : Option _ → ℂ := fun o => o.elim 1 fun i => aux_sym_1403 (co M T) (Z.β i) / aux_sym_1403 (co M T) (Z.β' i)
      have := (aux_le_lem_6591 k.hRK (x := y) (fun e => one_ne_zero (congrFun e none)) x0 (of_complex_lem_564 D Z aux_sym_5944 le_sup_left
        fun i => (div_one (y (some i))).subst (motive := (· ∈ aux_sym_4696 (aux_sym_4696 K (D.θ T)) y)) (mem_of_subfield_complex_lem_5 _ y none (some i)))).trans
          (of_complex_lem_13 k.hRK (aux_sym_4696 K (D.θ T)) rfl)
      have := (k.hRK _ _ K _ _ t0 x0).2.1
      omega
    refine ⟨aux_le_lem_6591 k.hRK x0 t0 fun i j => aux_lem_29707 (mem_of_subfield_complex_lem_4 hN x0 (mem_of_subfield_complex_lem_5 K _) i j), up, fun a =>
      eq_of_forall_le_iff fun n => ((((G.f.fld_1557 _ _ _ _ _ D.model).2 d0 K a T hT).2 c₀ hc).2 n).trans
        ((k.hRK _ _ K _ _ t0 t0).1 c₀ hc n).symm, fun s => up.antisymm ?_⟩
    obtain ⟨j, hj⟩ := ((k.hRK _ _ K _ _ t0 t0).1 c₀ hc _).1 le_rfl
    obtain ⟨α, n, hn, hα⟩ := option_ne_zero_lem (Sum.elim Z.β fun i => D.α (j i)) (Sum.elim Z.β' fun _ => D.α c₀) (by
      rintro (i | i)
      exacts [Z.deg i, (D.hom _ _).1])
    have a0 := (hα (co M T) (by rintro (i | i); exacts [(aux_sym_5944.2 i).2, hc])).1
    have aux_sym_3129 : aux_sym_176 α (co M T) ≠ 0 := fun e => a0 (congrFun e _)
    obtain ⟨S, h1, h2⟩ := finrank_complex_iff_lem Z
    rw [add_comm]
    refine (((k.hRK _ _ K _ _ aux_sym_3129 aux_sym_3129).1 none a0 _).2 ⟨fun i => some (finSumFinEquiv.symm i),
      AlgebraicIndependent.comp (x := fun i => aux_sym_176 α (co M T) (some i) / aux_sym_176 α (co M T) none)
        (aux_iff_lem_877.2 fun R o e => eq_zero_of_mvpoly_subfield_lem hj o fun t ht => ?_) _ finSumFinEquiv.symm.injective⟩).trans
      (aux_le_lem_6591 k.hRK x0 aux_sym_3129 fun i j => aux_lem_29707 (mem_of_subfield_complex_lem_4 hn x0 (mem_of_subfield_complex_lem_5 K _) i j))
    choose a ha using fun i => (⟨_, log_eq_of_complex_lem_4 (div_ne_zero (ht i) (div_ne_zero (aux_sym_5944.2 i).1 (aux_sym_5944.2 i).2))⟩ : ∃ a, ex a = _)
    have m := (h1 _).2 ⟨a, rfl⟩
    have aux_sym_9701 := aux_eq_lem_8435 (M := M) l aux_sym_8407 hT (aux_lem_6210 D.symm m)
    have w := (aux_lem_8873 l D.symm hT).ge ⟨_, m, rfl⟩
    obtain ⟨a1, a2⟩ := hα (co M (T + aux_sym_161 g (∑ j, a j • S j))) (by
      rintro (i | i) <;> rw [aux_sym_9701]
      exacts [mul_ne_zero (aux_ne_zero_lem_866 _) (aux_sym_5944.2 i).2, mul_ne_zero (aux_ne_zero_lem_866 _) hc])
    rw [← eval_eq_zero_of_mvpoly_subfield_lem (X := aux_sym_10858 g r) (θ := fun x => aux_sym_176 α (co M x)) ⟨w.1, fun f h => (s w).2 f (subset_of_subfield_complex_lem _ hn K h)⟩
      a1 some o e]
    congr 2
    funext i
    refine .symm ((a2 i).trans ?_)
    rcases i with i | i
    · rw [Sum.elim_inl, Sum.elim_inl, aux_sym_9701, aux_sym_9701, h2, add_comm, aux_lem_32162, mul_assoc, mul_div_mul_left _ _ (aux_ne_zero_lem_866 _),
        mul_div_assoc, ha]
      exact div_mul_cancel₀ _ (div_ne_zero (aux_sym_5944.2 i).1 (aux_sym_5944.2 i).2)
    · exact aux_lem_30461 (pu T hT _ w) _ _
  · have fwd : ∀ γ, AuxNs3229 γ → ∀ f ∈ D.aux_sym_4243, ∃ f' ∈ D.aux_sym_4243, ∀ T ∈ aux_sym_10858 g r, f T = 0 ↔ f' (aux_sym_47 γ.1 T) = 0 := by
      rintro γ hγ _ ⟨m, P, hP, -, rfl⟩
      obtain ⟨e, e0, h⟩ := b.mono
      obtain ⟨π, ζ, h1, h2, h3⟩ := h γ hγ
      choose ι hι using D.perm (π none)
      refine ⟨_, ⟨_, bind₁ (fun i => C (aux_sym_1403 ζ (D.α i))⁻¹ * X (ι i)) P, hP.aeval _ fun i => isHomogeneous_C_mul_X _ _,
        fun _ => trivial, rfl⟩, fun T hT => ?_⟩
      obtain ⟨s, -, hs⟩ := h3 T hT
      have s0 : s ≠ 0 := fun z => aux_lem_29386 b (aux_sym_9938 G l hγ hT) (funext fun i => by
        simpa [z] using hs (i.1, (π i.1).symm i.2))
      have : (fun i => eval (D.θ (aux_sym_47 γ.1 T)) (C (aux_sym_1403 ζ (D.α i))⁻¹ * X (ι i))) = s ^ N • D.θ T := funext fun i => by
        rw [map_mul, eval_C, eval_X, inv_mul_eq_iff_eq_mul₀ (aux_iff_lem_1413.2 fun k _ z => by simpa [z, e0.ne'] using h1 k)]
        change aux_sym_1403 _ _ = _ * (_ * aux_sym_1403 _ _)
        rw [hι, aux_eq_lem_2940, ← hN i, ← eq_of_complex_lem_480, ← eq_of_complex_lem_632]
        congr 1
        funext k
        rw [← h2 k.1]
        exact (hs k).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)
      simp only [eval_eq_lem_132, this, aux_lem_5346 hP]
      simp [s0]
    refine ⟨fun T T' h => ⟨h.1, h.2 ▸ aux_sym_9938 G l hγ h.1⟩, fun T h => ⟨_, h, rfl⟩, fun T h =>
      ⟨_, aux_sym_9938 G l (aux_lem_7420 l hγ) h, by simpa using (aux_sym_3653 G l (aux_lem_7420 l hγ) h).symm⟩, fun f h =>
        (fwd γ hγ f h).imp fun f' a => ⟨a.1, fun T T' h => h.2 ▸ a.2 T h.1⟩, fun f h =>
        (fwd _ (aux_lem_7420 l hγ) f h).imp fun f' a => ⟨a.1, fun T T' h => ?_⟩⟩
    rw [h.2, a.2 _ (aux_sym_9938 G l hγ h.1), aux_sym_3653 G l hγ h.1]

end aux_sym_2832.C
