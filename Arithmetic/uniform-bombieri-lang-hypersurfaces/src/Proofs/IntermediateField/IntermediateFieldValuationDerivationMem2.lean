import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEq2
import Proofs.IntermediateField.IntermediateFieldValuationDerivation22
set_option autoImplicit false

namespace aux_sym_9017.AuxNs3097
open IntermediateField Set AuxNs5267.aux_sym_2504.J aux_sym_10583 Submodule Filter aux_sym_9017.AuxNs572.AuxNs57
open AuxNs5267.aux_sym_2504 (aux_sym_2504 AuxNs720 aux_sym_8188 aux_sym_5292 aux_sym_4713 aux_sym_9773 aux_sym_2528 aux_sym_211)
open AuxNs5267.aux_sym_9203 (aux_sym_7723 aux_sym_7879 aux_sym_22)
open AuxNs5946 (aux_sym_7787)

theorem mem_of_derivation_mvpoly_lem {W : aux_sym_7879 aux_sym_7787} (red : aux_sym_22 W) {S σ : Type} [Field S] [Algebra aux_sym_7787 S] [aux_sym_7723 aux_sym_7787 S] [Fintype σ] [DecidableEq σ] {w h : σ → S} {Δ : σ → Derivation aux_sym_7787 S S}
    (f : AuxStruct153 w Δ) {A : S} {n r : ℕ} {G H N : Submodule aux_sym_7787 S} {U : Set S} (fN : N.FG) (u : U ⊆ N) (aux_sym_1573 : AuxNs5267.aux_sym_9203.aux_sym_8606 W w n G {r} (fun _ => H) U)
    (z : aux_sym_7980 Δ h ≠ 0) (n0 : 0 < n) (aux_sym_1009 : r % n = 1 % n) {P : MvPolynomial σ aux_sym_7787} {γ : σ →₀ ℕ} (hγ : γ ∈ P.support) (a : (A * ∏ j, h j) ^ n ∈ G)
    (b : (A * ∏ j, h j) ^ r * MvPolynomial.aeval h P / (∏ i, h i ^ (γ i + 1)) * aux_sym_7980 Δ h ∈ H) : A * aux_sym_7980 Δ h ∈ N := by
  have h0 : ∀ i, h i ≠ 0 := fun i e => z (Matrix.det_eq_zero_of_column_eq_zero i fun a => (congrArg (Δ a) e).trans (map_zero _))
  obtain ⟨c, c1, b⟩ : ∃ c : (σ →₀ ℕ) → aux_sym_7787, c γ = 1 ∧ (A * ∏ j, h j) ^ r * (∑ α ∈ P.support, algebraMap aux_sym_7787 S (c α) * ∏ i, h i ^ α i) *
      (∏ i, (h i)⁻¹ ^ (γ i + 1)) * aux_sym_7980 Δ h ∈ H := by
    refine ⟨fun α => (P.coeff γ)⁻¹ * P.coeff α, inv_mul_cancel₀ (MvPolynomial.mem_support_iff.1 hγ), ?_⟩
    convert H.smul_mem (P.coeff γ)⁻¹ b using 1
    simp only [map_mul, mul_assoc (algebraMap aux_sym_7787 S _), ← Finset.mul_sum, inv_pow, Finset.prod_inv_distrib]
    rw [Algebra.smul_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    ring
  have : aux_sym_7723 aux_sym_7787 aux_sym_7787 := aux_sym_5923 (fg_top_iff.2 inferInstance)
  obtain ⟨aux_sym_5336, -, aux_sym_5555, aux_sym_3657⟩ := AuxNs5267.aux_sym_9203.aux_sym_6199 W red aux_sym_7787 S
  have e0 : ∃ᶠ p in aux_sym_8188, p.Prime ∧ p ≡ 1 [MOD n] := frequently_inf_principal.2 ((Nat.frequently_atTop_modEq_one n0.ne').mono fun _ a => ⟨a.1, a⟩)
  have e1 : ∀ᶠ p in aux_sym_8188, r ≤ p ∧ P.totalDegree < p := mem_inf_of_left ((eventually_ge_atTop _).and (eventually_gt_atTop _))
  obtain ⟨p, ⟨pp, p1⟩, ⟨⟨l, l'⟩, ⟨o⟩, _, _⟩, ⟨aux_sym_1323, aux_sym_1492⟩, ⟨aux_sym_4257, aux_sym_9620⟩, ⟨m1, aux_sym_1112, aux_sym_9946⟩, aux_sym_3185, aux_sym_8362⟩ := (e0.and_eventually ((e1.and aux_sym_5336).and (((aux_sym_5555 {A * aux_sym_7980 Δ h} (finite_singleton _)).and
    (aux_sym_3657 _ N (fg_span_singleton (A * aux_sym_7980 Δ h)) fN).1).and ((((AuxNs5267.aux_sym_9203.aux_sym_6815 W red S S).2 σ w Δ ⟨f.dual, f.tb.1, (aux_sym_98 f).1, (aux_sym_98 f).2⟩).and aux_sym_1573).and
      (((red.mem S A).and ((eventually_all.2 fun j => red.mem S (h j)).and (red.mem S (aux_sym_7980 Δ h)⁻¹))).and
        ((eventually_all.2 fun j => red.mem S (h j)⁻¹).and ((eventually_all_finset P.support).2 fun α _ => red.mem S (algebraMap aux_sym_7787 S (c α))))))))).exists
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' l).1 (Nat.ModEq.trans aux_sym_1009 p1.symm)
  replace hj : p = n * j + r := by omega
  obtain ⟨D, fr, d⟩ := aux_sym_4257
  obtain ⟨C, cc⟩ := AuxNs5267.aux_sym_2504.aux_sym_646 _ _ _ σ _ D pp fr
  have J : aux_sym_6687 (aux_sym_2058 _) (aux_sym_7980 Δ h) (aux_sym_211 D (aux_sym_4713 (W S p) ∘ h)) := aux_sym_6687.det fun a b => (aux_decl_167 (d a _ (aux_sym_1112 b)).1).imp fun _ q => q.trans (d a _ (aux_sym_1112 b)).2.symm
  have T : aux_sym_6687 (aux_sym_2058 _) (∏ i, h i) (∏ i, (aux_sym_4713 (W S p) ∘ h) i) := aux_sym_6687.aux_decl_100 fun i => aux_decl_167 (aux_sym_1112 i)
  have I : aux_sym_6687 (aux_sym_2058 _) (∏ i, (h i)⁻¹ ^ (γ i + 1)) (∏ i, aux_sym_4713 (W S p) (h i)⁻¹ ^ (γ i + 1)) := aux_sym_6687.aux_decl_100 fun i => (aux_decl_167 (aux_sym_3185 i)).pow _
  have Y : aux_sym_6687 (aux_sym_2058 (W S p)) (∑ α ∈ P.support, algebraMap aux_sym_7787 S (c α) * ∏ i, h i ^ α i)
      (∑ α ∈ P.support, algebraMap (aux_sym_5292 (W aux_sym_7787 p)) _ (aux_sym_4713 (W aux_sym_7787 p) (c α)) * ∏ i, (aux_sym_4713 (W S p) ∘ h) i ^ α i) := by
    rw [← Finset.sum_attach, ← Finset.sum_attach P.support]
    exact Finset.sum_hom_rel (r := aux_sym_6687 (aux_sym_2058 (W S p))) ⟨zero_mem _, map_zero _⟩ fun α _ _ => aux_sym_6687.add
      (aux_sym_6687.mul ((aux_decl_167 (aux_sym_8362 _ α.2)).imp fun _ q => q.trans (o.aux_sym_2756.2 _).symm) (aux_sym_6687.aux_decl_100 fun i => (aux_decl_167 (aux_sym_1112 i)).pow _))
  have aux_sym_6704 := J.mul (aux_decl_167 aux_sym_9946)
  rw [mul_inv_cancel₀ z] at aux_sym_6704
  obtain ⟨C', c', e⟩ := AuxNs5267.aux_sym_2504.aux_sym_7737 _ _ _ σ _ D pp fr C _ cc (left_ne_zero_of_mul_eq_one (aux_sym_6704.2.symm.trans (map_one _)))
  have aux_sym_2756 : ∀ (X : Submodule aux_sym_7787 S) a b, a ∈ X → aux_sym_6687 (aux_sym_2058 _) a b → b ∈ aux_sym_2528 (W aux_sym_7787 p) (W S p) X := fun X a b m q => subset_span ⟨a, m, aux_lem_50 q⟩
  have x := aux_sym_9620 C cc j _ (Finset.mem_singleton_self _) hj _ (Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (aux_sym_2756 _ _ _ a (((aux_decl_167 m1).mul T).pow n)) j)
    (aux_sym_2756 _ _ _ b ((((((aux_decl_167 m1).mul T).pow r).mul Y).mul I).mul J)))
  have := Fact.mk pp
  have y := mono (k := aux_sym_5292 (W aux_sym_7787 p)) (fun c => surjective_frobenius _ p c) c'.lin c'.mon pp.pos (u' := fun i => aux_sym_4713 (W S p) (h i)⁻¹) (fun i => by
      have := (aux_decl_167 (aux_sym_1112 i)).mul (aux_decl_167 (aux_sym_3185 i))
      rw [mul_inv_cancel₀ (h0 i)] at this
      exact this.2.symm.trans (map_one _)) (fun α => aux_sym_4713 (W aux_sym_7787 p) (c α)) hγ ((congrArg _ c1).trans (aux_lem_50 aux_sym_6687.aux_sym_62))
    fun α hα i => ((MvPolynomial.monomial_le_degreeOf i hα).trans (MvPolynomial.degreeOf_le_totalDegree _ _)).trans_lt l'
  rw [show ∀ a T Y I J : aux_sym_5292 (W S p), ((a * T) ^ n) ^ j * ((a * T) ^ r * Y * I * J) = a ^ (n * j + r) * (T ^ (n * j + r) * Y * I) * J from fun _ _ _ _ _ => by ring,
    ← hj, e, c'.lin, y, mul_one, ← aux_lem_50 ((aux_decl_167 m1).mul J)] at x
  exact aux_sym_1492.2.2 (aux_sym_1323.1.trans_le (span_mono (image_singleton.trans_subset (singleton_subset_iff.2 (image_mono u x))))) (mem_span_singleton_self _)

theorem aux_sym_776 {S σ σ' : Type} [Field S] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] (ε : σ' ≃ σ) {p : ℕ} {u : σ → S} {C : S →+ S}
    (c : AuxNs720 p u C) : AuxNs720 p (u ∘ ε) C := ⟨fun g => aux_sym_6354 ε (c.gen g), c.lin, aux_eq_lem_481 ε c.mon⟩
theorem of_submodule_finset_lem_3 {W : aux_sym_7879 aux_sym_7787} {S σ σ' : Type} [Field S] [Algebra aux_sym_7787 S] [aux_sym_7723 aux_sym_7787 S] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] (ε : σ' ≃ σ) {w : σ → S}
    {n : ℕ} {G : Submodule aux_sym_7787 S} {I : Finset ℕ} {H : ℕ → Submodule aux_sym_7787 S} {U : Set S} (aux_sym_1573 : AuxNs5267.aux_sym_9203.aux_sym_8606 W (w ∘ ε) n G I H U) : AuxNs5267.aux_sym_9203.aux_sym_8606 W w n G I H U := by
  refine Eventually.mono aux_sym_1573 ?_
  intro p h _ C c
  exact h C (aux_sym_776 (u := aux_sym_4713 (W S p) ∘ w) ε c)

theorem aux_lem_7709 (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_9394 : aux_sym_9017.cardDef_144) (lim : aux_sym_9017.AuxNs5132) (hres : aux_sym_9017.AuxNs3175) : mvpolyRingHomAlgHomDef_10 := by
  intro L S σ σ' _ _ _ _ _ _ _ _ O φ i ε u E w Δ aux_sym_6786 lo cs f aux_sym_3308 un hw f' v P A n r g η z n0 aux_sym_1009 γ hγ hg hη
  obtain ⟨W, red⟩ := AuxNs5267.aux_sym_9203.aux_lem_87 (k := aux_sym_7787)
  have := aux_sym_5923 f.fg
  have := aux_sym_5923 f'.fg
  obtain ⟨M, aux_sym_6060, aux_sym_1573, -, l⟩ := lim W red L σ u n r _ _ n0 (fg_span_singleton g) (fg_span_singleton η) E f
  obtain ⟨d, aux_sym_8300, -⟩ := aux_sym_1466 aux_sym_7787 L f.fg σ O u i aux_sym_3308
  have aux_sym_2887 : ∀ a b, a * b ∈ O → ∀ b' ∈ span aux_sym_7787 {b}, a * b' ∈ O := fun a b m b' q => by
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 q
    rw [mul_smul_comm, Algebra.smul_def]
    exact mul_mem (d.2 c) m
  have h_step_53953 : ∀ m ∈ M, u i * m ∈ O := fun m q => aux_sym_308 aux_sym_9394 f d aux_sym_3308 un (l O d 0 _ (inv_ne_zero un.1) (.inl ⟨1, by
    rw [map_inv₀]
    exact one_lt_pow₀ ((one_lt_inv₀ ((Valuation.pos_iff _).2 un.1)).2 un.2.1) n0.ne', aux_sym_4680 ⟨u, aux_sym_8300, ((O.valuation_le_one_iff g).2 hg.1).trans_eq
      (by rw [mul_zero, pow_zero, one_mul])⟩ d.2⟩) m q)
  obtain ⟨N, fN, hN⟩ := aux_sym_4418 cs aux_sym_6060 h_step_53953
  have aux_sym_8178 := hres W red L σ u n r _ _ n0 (fg_span_singleton g) (fg_span_singleton η) S O i φ (w ∘ ε) M aux_sym_3308 un aux_sym_6786 lo cs hw aux_sym_6060
      (fun b q => one_mul b ▸ aux_sym_2887 1 g (mul_mem (one_mem O) hg.1) b q) (fun b q => by
        obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 q
        rw [mul_add]
        exact add_mem (aux_sym_2887 _ _ hη.1 a p) (h_step_53953 a' p')) aux_sym_1573
  obtain ⟨m, q, e⟩ := (hN _).1 (mem_of_derivation_mvpoly_lem (A := A) (h := v) (U := aux_decl_375 φ ((u i * ·) '' M)) (G := span aux_sym_7787 (aux_decl_375 φ (span aux_sym_7787 {g} : Submodule aux_sym_7787 L)))
    (H := span aux_sym_7787 (aux_decl_375 φ ((u i * ·) '' (span aux_sym_7787 {η} : Submodule aux_sym_7787 L)))) red f' fN
    (fun b ⟨a, ⟨m, q, e⟩, e'⟩ => (hN b).2 ⟨m, q, h_step_53953 m q, (congrArg φ (Subtype.ext e)).trans e'⟩)
    (of_submodule_finset_lem_3 ε aux_sym_8178) z n0 aux_sym_1009 hγ (subset_span ⟨⟨g, hg.1⟩, mem_span_singleton_self g, hg.2⟩)
    (subset_span ⟨⟨_, hη.1⟩, ⟨η, mem_span_singleton_self η, rfl⟩, hη.2⟩))
  exact ⟨m, e, fun U aux_sym_1596 a β h_step_31829 x y => l U aux_sym_1596 a β h_step_31829 (.inr ⟨aux_sym_4680 x aux_sym_1596.2, aux_sym_4680 y aux_sym_1596.2⟩) m q⟩

theorem aux_sym_18 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_9394 : aux_sym_9017.cardDef_144) (rel : aux_sym_9017.auxDef_3761) (log : aux_sym_9017.auxDef_13449) (lim : aux_sym_9017.AuxNs5132) (hres : aux_sym_9017.AuxNs3175) : aux_sym_9017.auxDef_8735 :=
  of_log_lem_30 aux_sym_7649 aux_sym_9394 rel log (aux_lem_7709 aux_sym_1466 aux_sym_9394 lim hres)
end aux_sym_9017.AuxNs3097
