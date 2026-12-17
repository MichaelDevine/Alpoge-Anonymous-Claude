import Proofs.General.AuxDefs62
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly153
import Proofs.MvPolynomial.MvpolyPolyMatrix166

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.aux_sym_6599
open Matrix Complex aux_sym_9078 Filter Topology aux_sym_2832 aux_sym_2832.aux_sym_7288 aux_sym_2832.aux_sym_7288.aux_sym_2880
open MvPolynomial (aeval eval X C rename bind₁ aeval_X aeval_rename aeval_bind₁)
variable {g r M : ℕ} {𝔲 : aux_sym_2832.Sub r} {ι κ : Type}

theorem aux_sym_9449 [Fintype κ] {k : AuxStruct297} [NumberField k] (y : κ → k) : 0 ≤ ht y :=
  (Finset.sum_nonneg fun i _ => aux_le_lem_3373 (y i)).trans (aux_sym_2880.aux_sym_8026 y).ge
theorem spec {F : MvPolynomial (ι ⊕ κ) ℤ} {k : ℕ} (h : F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) (a : ι → ℂ) :
    ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous k ∧ ∀ x, eval x P = aeval (Sum.elim a x) F := by
  refine ⟨aeval (Sum.elim (fun i => C (a i)) X) F, ?_, fun x => ?_⟩
  · rw [F.as_sum, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
    rw [MvPolynomial.aeval_monomial, ← h (MvPolynomial.mem_support_iff.1 hd), Finsupp.weight_apply, eq_intCast, ← map_intCast (C : ℂ →+* MvPolynomial κ ℂ)]
    refine (MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ => ?_).C_mul _
    beta_reduce
    rw [smul_eq_mul, mul_comm]
    cases i
    exacts [(MvPolynomial.isHomogeneous_C _ _).pow _, (MvPolynomial.isHomogeneous_X _ _).pow _]
  · refine (MvPolynomial.comp_aeval_apply _ (eval x).toIntAlgHom F).trans (congrArg (aeval · F) (funext ?_))
    exact Sum.rec (fun _ => MvPolynomial.eval_C _) fun _ => MvPolynomial.eval_X _
theorem aux_iff_lem_698 {F : MvPolynomial (ι ⊕ κ) ℤ} (h : ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) (a : ι → ℂ)
    {x y : κ → ℂ} (e : aux_sym_5591 x y) : aeval (Sum.elim a x) F = 0 ↔ aeval (Sum.elim a y) F = 0 := by
  obtain ⟨s, s0, rfl⟩ := e
  obtain ⟨P, p1, p2⟩ := spec h.choose_spec a
  rw [← p2, ← p2, aux_lem_5346 p1, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]

def aux_sym_1908 (D : aux_sym_2832.AuxNs462 g r M 𝔲) (𝒢 : Finset (MvPolynomial (ι ⊕ Fin D.n) ℤ)) (a : ι → ℂ) : Set (aux_sym_3628 (g + r)) :=
  {p ∈ aux_sym_10858 g r | ∀ F ∈ 𝒢, aeval (Sum.elim a (D.θ p)) F = 0}
theorem mvpoly_aeval_ne_zero_lem_34 (D : aux_sym_2832.AuxNs462 g r M 𝔲) (c₀ : aux_sym_6554 r → aux_sym_9078.aux_sym_6119 g M) {T₀ : aux_sym_3628 (g + r)} (h : T₀ ∈ aux_sym_10858 g r) : ∃ (e : Fin D.n → aux_sym_6554 r → ℤ)
    (φ : Fin D.n → MvPolynomial (aux_sym_3063 g r M ⊕ Fin D.n) ℤ), (∀ i, aux_sym_8204 𝔲 (e i)) ∧ ∀ T, (∀ o, aux_sym_2832.co M T (o, c₀ o) ≠ 0) →
      aux_sym_5591 (fun i => aeval (aux_sym_10007 c₀ e T) (φ i)) (D.θ T) := by
  classical
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 (D.model.ne _ h)
  let b : Fin D.n → aux_sym_6554 r → ℕ := fun i o => ∑ c, D.α i (o, c)
  refine ⟨fun i o => (b i o : ℤ) - b i₀ o, fun i => (∏ k, X (.inl k) ^ D.α i k) * X (.inr i), fun i => ?_, fun T aux_sym_8036 => ?_⟩
  · obtain ⟨a1, a2⟩ := D.hom i i₀
    refine ⟨?_, fun S hS => ?_⟩
    · rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type] at a1
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact_mod_cast a1
    · have := a2 S hS
      rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
        Fintype.sum_prod_type] at this
      simp only [eq_of_matrix_lem_462, ← Finset.sum_mul] at this
      push_cast [b]
      simp only [sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 this
  have n1 : ∀ i, ∏ o, aux_sym_2832.co M T (o, c₀ o) ^ b i o ≠ 0 := fun i => Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (aux_sym_8036 o)
  refine ⟨_, n1 i₀, funext fun i => ?_⟩
  have h_step_23773 : D.θ T i = ∏ k, aux_sym_2832.co M T k ^ D.α i k := Finsupp.prod_fintype _ _ fun _ => pow_zero _
  have aux_sym_6544 : ∏ k : aux_sym_3063 g r M, aux_sym_2832.co M T (k.1, c₀ k.1) ^ D.α i k = ∏ o, aux_sym_2832.co M T (o, c₀ o) ^ b i o := by
    rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun o _ => Finset.prod_pow_eq_pow_sum _ (fun c => D.α i (o, c)) (aux_sym_2832.co M T (o, c₀ o))
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_prod, map_pow, aeval_X, aux_sym_10007, Sum.elim_inl,
    Sum.elim_inr, div_pow, zpow_sub₀ (aux_sym_8036 _), zpow_natCast, Finset.prod_div_distrib, h_step_23773, aux_sym_6544]
  rw [div_mul_div_cancel₀ (n1 i), mul_div_cancel₀ _ (n1 i₀)]
theorem aux_lem_27292 (aux_sym_8362 : finrankComplexIInfDef) {D : aux_sym_2832.AuxNs462 g r M 𝔲} {𝒢 : Finset (MvPolynomial (ι ⊕ Fin D.n) ℤ)}
    (h : ∀ F ∈ 𝒢, ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) {c₀ : aux_sym_6554 r → aux_sym_9078.aux_sym_6119 g M}
    {ψ : aux_sym_3628 (g + r) → Fin D.n → ℂ} (hψ : ∀ T, (∀ o, aux_sym_2832.co M T (o, c₀ o) ≠ 0) → aux_sym_5591 (ψ T) (D.θ T)) {a : ι → ℂ} {T Δ : aux_sym_3628 (g + r)}
    (hT : T ∈ aux_sym_1908 D 𝒢 a) (ne : ∀ o, aux_sym_2832.co M T (o, c₀ o) ≠ 0) {S : aux_sym_3628 r} (h1 : Δ.IsSymm) (h2 : aux_sym_358 Δ = 0) (h3 : S.IsSymm)
    (aux_sym_2268 : complexDistDef_24 𝔲 (aux_sym_1908 D 𝒢 a) T) (h4 : ∀ F ∈ 𝒢, ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim a (ψ (aux_sym_8474 T Δ S s))) F = 0) {Y : Type}
    {e : Y → aux_sym_6554 r → ℤ} (he : ∀ χ, aux_sym_8204 𝔲 (e χ)) (j) : ∀ᶠ s in 𝓝 (0 : ℂ), aux_sym_10007 c₀ e (aux_sym_8474 T Δ S s) j = aux_sym_10007 c₀ e T j := by
  obtain ⟨_, 𝒢', -, k⟩ := aux_sym_187 aux_sym_8362 g r M 𝔲 D ⊤ (aux_sym_1908 D 𝒢 a) c₀ ⟨(fun F p => aeval (Sum.elim a (D.θ p)) F) '' 𝒢,
    Set.forall_mem_image.2 fun F m => (spec (h F m).choose_spec a).elim fun P u => ⟨_, P, u.1, fun _ => trivial,
      funext fun p => (u.2 _).symm⟩, Set.ext fun p => and_congr_right fun _ => ⟨fun u _ ⟨F, m, e⟩ => e ▸ u F m, fun u F m => u _ ⟨F, m, rfl⟩⟩⟩
  have ac := aux_lem_11520 (M := M) hT.1 h1 h2 h3
  have aux_sym_3724 : ∀ o c, Differentiable ℂ fun s => aux_sym_2832.co M (aux_sym_8474 T Δ S s) (o, c) := fun o c => by
    simp only [fun s => (ac s).2 o c]
    exact (complex_deriv_lem_195 hT.1.2 c _ _).mul (by unfold ex; fun_prop)
  refine (k T hT ne).2 Δ S h1 h2 h3 aux_sym_2268 (fun f m => ?_) Y e he j
  filter_upwards [(eventually_all_finset 𝒢).2 h4, eventually_all.2 fun o =>
    (aux_sym_3724 o (c₀ o)).continuous.continuousAt.eventually_ne (by rw [aux_eq_lem_8306]; exact ne o)] with s s1 s2
  exact (k _ ⟨(ac s).1, fun F u => (aux_iff_lem_698 (h F u) a (hψ _ s2)).1 (s1 F u)⟩ s2).1 f m

theorem mvpoly_complex_eq_zero_of_derivation_lem (flow : derivDef_6) [Fintype ι] [Fintype κ] {𝒰 : Ultrafilter ℕ} {F : Subfield (Germ (𝒰 : Filter ℕ) ℂ)}
    (δ : Derivation F (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) (hK : ∀ a ∈ (⊥ : Subfield ℂ), δ (aux_sym_157 𝒰 fun _ => a) = 0)
    {a : ℕ → ι → ℂ} (ha : ∀ i, δ (aux_sym_157 𝒰 (a · i)) = 0) {x : ℕ → ℂ → κ → ℂ} (tr : ∀ j, (fun s m => x m s j) ∈ aux_sym_1065 δ)
    {𝒟 : κ → MvPolynomial κ ℚ} (aux_sym_9748 : ∀ m, ∀ᶠ s in 𝓝 (0 : ℂ), ∀ j, HasDerivAt (x m · j) (aeval (x m s) (𝒟 j)) s) :
    ∀ᶠ m in (𝒰 : Filter ℕ), ∀ f : MvPolynomial (ι ⊕ κ) ℤ, (∀ m, aeval (Sum.elim (a m) (x m 0)) f = 0) →
      ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim (a m) (x m s)) f = 0 := by
  replace aux_sym_9748 : ∀ m, ∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt (fun s => Sum.elim (a m) (x m s)) (fun j => aeval (Sum.elim (a m) (x m s))
      (Sum.elim (fun _ => 0) (fun j => rename .inr (MvPolynomial.map (algebraMap ℚ (⊥ : Subfield ℂ)) (𝒟 j))) j)) s := fun m =>
    (aux_sym_9748 m).mono fun s hs => hasDerivAt_pi.2 (Sum.rec (fun i => (hasDerivAt_const s (a m i)).congr_deriv (map_zero _).symm) fun j =>
      (hs j).congr_deriv (by simp only [Sum.elim_inr, aeval_rename, Sum.elim_comp_inr, MvPolynomial.aeval_map_algebraMap]))
  replace tr : ∀ j, (fun s m => Sum.elim (a m) (x m s) j) ∈ aux_sym_1065 δ := Sum.rec (fun i => of_complex_lem_259 (ha i)) tr
  refine (flow 𝒰 ⊥ _ (fun m => Sum.elim (a m) (x m 0)) _ (δ.restrictScalars ℤ) {f | ∀ m, aeval (Sum.elim (a m) (x m 0)) f = 0} hK
    (fun j => eq_of_complex_deriv_lem_5 (tr j) (.of_forall fun m => hasDerivAt_pi.1 (aux_sym_9748 m).self_of_nhds j)) fun _ h => h).mono fun m hm f hf => ?_
  simpa only [MvPolynomial.aeval_map_algebraMap] using hm _ (analyticAt_iff_eventually_differentiableAt.2 ((aux_sym_9748 m).mono
    fun s h => h.differentiableAt)) rfl (aux_sym_9748 m) (MvPolynomial.map (algebraMap ℤ _) f) fun m =>
      (MvPolynomial.aeval_map_algebraMap _ _ _).trans (hf m)
theorem aux_sym_9607 {Y : Type} [Fintype Y] [Fintype ι] {S : AuxNs2700} {D : AuxStruct249 S (aux_sym_6554 r) (aux_sym_9078.aux_sym_6119 g M) Y} {T : ℕ → aux_sym_3628 (g + r)} {𝒟} (L : aux_sym_6097 D T 𝒟)
    (hD : D.AuxNs149) [Nonempty (aux_sym_9078.aux_sym_6119 g M)] (h0 : auxDef_6) (h_step_41160 : intermediateFieldDerivationMatrixDef_3) (aux_sym_3533 : matrixDetSubfieldDef) (flow : derivDef_6) (tan : derivationComplexDerivDef_4 g M)
    (hK : ∀ a ∈ (⊥ : Subfield ℂ), aux_sym_157 S.𝒰 (fun _ => a) ∈ D.k₀) (a : ℕ → ι → ℂ) (ha : ∀ i, aux_sym_157 S.𝒰 (a · i) ∈ D.k₀)
    (h : ∀ m (Δ : aux_sym_3628 (g + r)) (Z : aux_sym_3628 r), Δ.IsSymm → aux_sym_358 Δ = 0 → Z.IsSymm → (∀ f : MvPolynomial (ι ⊕ (aux_sym_3063 g r M ⊕ Y)) ℤ,
      (∀ m, aeval (Sum.elim (a m) (aux_sym_10007 D.c₀ D.e (T m))) f = 0) →
        ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim (a m) (aux_sym_10007 D.c₀ D.e (aux_sym_8474 (T m) Δ Z s))) f = 0) →
      ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), aux_sym_10007 D.c₀ D.e (aux_sym_8474 (T m) Δ Z s) j = aux_sym_10007 D.c₀ D.e (T m) j) : False := by
  obtain ⟨δ, ⟨j, hj⟩, h1, h2⟩ := hD.aux_sym_216 h0 h_step_41160 aux_sym_3533
  obtain ⟨Δ, G⟩ := L.aux_decl_35 tan δ
  obtain ⟨Z, aux_sym_5944, tr⟩ := L.aux_sym_752 G h1 h2
  have ci := fun m => eq_of_complex_lem_130 D.c₀ D.e (L.mem m) (G.1 m) (aux_sym_5944 m)
  have ev := mvpoly_complex_eq_zero_of_derivation_lem flow δ (fun a ha => AuxStruct249.aux_sym_5653 δ (hK a ha)) (fun i => AuxStruct249.aux_sym_5653 δ (ha i)) (x := fun m => aux_sym_3836 D.c₀ D.e (T m) (Δ m) (Z m)) tr
    (𝒟 := aux_decl_311 D.c₀ D.e 𝒟 D.W) fun m => (eventually_all.2 fun o => aux_lem_19921 (L.mem m).2 _ (aux_sym_2814 (Δ m) o) (L.aux_lem_10015.2 (L.ne m o))).mono
      fun s hs => aux_sym_1089 _ _ (L.mem m) (G.1 m) (aux_sym_5944 m) (L.aux_sym_7230 m) hs
  have e : ∀ m s (f : MvPolynomial (ι ⊕ (aux_sym_3063 g r M ⊕ Y)) ℤ), aeval (Sum.elim (a m) (aux_sym_3836 D.c₀ D.e (T m) (Δ m) (Z m) s))
      (rename (Sum.map id aux_sym_1850) f) = aeval (Sum.elim (a m) (aux_sym_10007 D.c₀ D.e (aux_sym_8474 (T m) (Δ m) (Z m) s))) f := fun m s f => by
    rw [aeval_rename, Sum.elim_comp_map, ci, Function.comp_id]
  have aux_sym_1141 : (fun s m => aux_sym_10007 D.c₀ D.e (aux_sym_8474 (T m) (Δ m) (Z m) s) j) ∈ aux_sym_1065 δ := by
    simp only [← ci]
    exact tr (aux_sym_1850 j)
  have := eq_of_complex_deriv_lem_5 (d := 0) aux_sym_1141 (ev.mono fun m hm => (hasDerivAt_const _ _).congr_of_eventuallyEq (h m _ _ (G.1 m).1 (G.1 m).2 (aux_sym_5944 m)
    (fun f hf => (hm _ fun m => (e m 0 f).trans (by rw [aux_eq_lem_8306, hf])).mono fun s u => (e m s f).symm.trans u) j))
  simp only [aux_eq_lem_8306, map_zero] at this
  rcases j with p | χ
  · exact hj ((congrArg δ (aux_sym_3134 (L.x p.1 p.2))).trans this)
  · exact hj ((congrArg δ (aux_sym_3134 (L.l χ))).trans this)

theorem aux_sym_6233 (𝔞 : AuxStruct182) (sz : numberFieldFinrankComplexDef) (u1 : aux_sym_4540) (h_step_41160 : intermediateFieldDerivationMatrixDef_3) (flow : derivDef_6) (aux_sym_3864 : aux_sym_7288.auxDef_1437) (aux_sym_2320 : matrixComplexExpDef_19) (tan : auxDef_12293) (aux_sym_7633 : sumProdDef_7)
    (aux_sym_3533 : matrixDetSubfieldDef) : numberFieldMvpolyFinrankDef_86 := by
  classical
  intro g
  have h0 := 𝔞.h0
  have good := 𝔞.b.fld_134
  have aux_sym_9404 := 𝔞.b.aux_sym_9596
  refine aux_sym_2832.AuxNs1460.mono (aux_sym_2832.AuxNs1460.aux_decl_400 (aux_sym_2832.AuxNs1460.aux_decl_400 (sz g) (tan g)) (aux_sym_2832.AuxNs1460.aux_decl_400 (aux_sym_2832.AuxNs1460.aux_decl_400 (aux_sym_7633 g) (good g))
    (show AuxNs1460 fun M => 4 ∣ M from ⟨4, by norm_num, fun _ _ h => h⟩))) ?_
  rintro M hM ⟨⟨⟨aux_sym_8737, sz⟩, tan⟩, ⟨aux_sym_7633, c, 𝒯, hg⟩, h4⟩ r 𝔲 D ι _ 𝒢 h𝒢
  suffices H : ∀ θ, ∃ C : ℝ, ∀ a (p : aux_sym_6279 D ⊥ (aux_sym_1908 D 𝒢 a) θ) (α : ι → p.k), (∀ i, (α i : ℂ) = a i) →
      ht p.y ≤ C * (finrankLogDef_3 p.k + p.t + Module.finrank ℚ p.k + ht α) by
    choose C hC using H
    refine ⟨∑ θ, |C θ|, fun k k₁ _ _ α V hV T hT y t a2 a3 aux_sym_6438 ⟨s, c, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ aux_sym_6135 aux_sym_1912 => ?_⟩
    subst hV
    have aux_sym_2364 := aux_sym_9449 α
    choose c' hc' using ((aux_sym_9404 g r M _ 𝒯 hg).off T aux_sym_6438.1).2
    obtain ⟨p1, p2, aux_sym_838⟩ := aux_lem_24013 k aux_sym_1912
    refine (hC (s, fun o => if aux_sym_2832.co M T (o, c o) = 0 then c' o else c o, {j | aux_sym_2832.co M T j = 0}) _
      ⟨T, k, k₁, inferInstance, inferInstance, y, t, hT, bot_le, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, aux_sym_8407, fun o => ?_, fun μ hμ => ?_,
        fun _ => Iff.rfl⟩ α fun _ => rfl).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (fun θ _ => abs_nonneg (C θ)) (Finset.mem_univ _))) (by positivity))
    · dsimp only
      split_ifs with h
      exacts [hc' o, h]
    · dsimp only
      rw [if_neg aux_sym_6691, if_neg ((aux_sym_5404 μ hμ).trans_ne aux_sym_6691), aux_sym_5404 μ hμ]
  clear hg
  rintro ⟨s, c₀, Z⟩
  by_contra hn
  simp only [not_exists, not_forall] at hn
  choose a p α hα hp using fun m : ℕ => hn ((m : ℝ) + 1)
  clear hn
  have aux_sym_9620 := fun m => aux_sym_9449 (α m)
  have aux_sym_4257 := fun m => aux_lem_24013 _ (p m).wt
  have q0 : ∀ m, 0 < finrankLogDef_3 (p m).k + (p m).t + Module.finrank ℚ (p m).k + ht (α m) := fun m => by
    linarith [(aux_sym_4257 m).1, (aux_sym_4257 m).2.1, (aux_sym_4257 m).2.2, aux_sym_9620 m]
  have aux_sym_7125 := fun a C a0 ha => aux_sym_6638 (a := a) (C := C) a0 ha q0 fun m => not_le.1 (hp m)
  let S : AuxNs2700 := ⟨hyperfilter ℕ, fun m => (p m).k, fun m => (p m).aux_sym_1319, fun m => ht (p m).y,
    fun m => (mul_pos (by positivity) (q0 m)).trans (not_le.1 (hp m)),
    aux_sym_7125 _ 1 (fun m => add_nonneg (aux_sym_4257 m).1 (aux_sym_4257 m).2.2.le) fun m => by linarith [(aux_sym_4257 m).2.1, aux_sym_9620 m]⟩
  obtain ⟨k₀, k₁, u1, aux_sym_8753, aux_sym_10939, u4⟩ := u1 S
  obtain ⟨e₁, he₁⟩ := aux_sym_4076 r 𝔲 s (p 0).bij
  obtain ⟨e₂, φ, he₂, hφ⟩ := mvpoly_aeval_ne_zero_lem_34 D c₀ (p 0).aux_sym_8060.1
  have pp : ∀ χ, aux_sym_8204 𝔲 (Sum.elim e₁ e₂ χ) := Sum.forall.2 ⟨fun μ => (he₁ μ).1, he₂⟩
  have hT : ∀ m, (p m).T ∈ aux_sym_10858 g r := fun m => (p m).aux_sym_8060.1
  have aux_sym_10199 := fun m c => mem_of_sum_prod_lem (fun e => (aux_sym_7633 r 𝔲 D).1 _ (hT m) _ e (p m).ζ (p m).rat) c pp
  have cn := fun m => aux_eq_lem_8891 (M := M) (hT m).1
  obtain ⟨z, hz⟩ : ∃ z : aux_sym_3063 g r M ⊕ (aux_sym_9930 r ⊕ Fin D.n) → ∀ m, (p m).k,
      ∀ j m, (z j m : ℂ) = aux_sym_10007 c₀ (Sum.elim e₁ e₂) (p m).T j := ⟨fun j m => ⟨_, aux_sym_10199 m c₀ j⟩, fun _ _ => rfl⟩
  have aux_sym_6799 : ∀ o c m, (z (.inl (o, c)) m : ℂ) = aux_sym_2832.co M (p m).T (o, c) / aux_sym_2832.co M (p m).T (o, c₀ o) := fun o c m => by
    rw [hz, aux_sym_10007, Sum.elim_inl]
  have aux_sym_9717 : ∀ c m, (z (.inl (none, c)) m : ℂ) = aux_sym_177 M (c₀ none) (aux_sym_358 (p m).T) c := fun c m => by
    rw [aux_sym_6799, cn, cn, aux_sym_177]
  have aux_sym_6786 : ∀ c, aux_sym_8122 S (z (.inl (none, c))) ∈ k₀ := fun c => by
    refine u1.ge (tendsto_nhds_iff_lem_6.2 (aux_sym_7125 (fun m => aux_sym_9766 (z (.inl (none, c)) m)) |aux_sym_8737| (fun m => aux_le_lem_3373 _) fun m => ?_))
    obtain ⟨y, hy⟩ : ∃ y : aux_sym_9078.aux_sym_6119 g M × aux_sym_9078.aux_sym_6119 g M → (p m).k,
        ∀ c, (y c : ℂ) = aux_sym_9136 M (aux_sym_358 (p m).T) c.1 / aux_sym_9136 M (aux_sym_358 (p m).T) c.2 :=
      ⟨fun c => ⟨aux_sym_9136 M (aux_sym_358 (p m).T) c.1 / aux_sym_9136 M (aux_sym_358 (p m).T) c.2, by
        have := aux_sym_10199 m (fun _ => c.2) (.inl (none, c.1))
        rwa [aux_sym_10007, Sum.elim_inl, cn, cn] at this⟩, fun _ => rfl⟩
    rw [show z (.inl (none, c)) m = y (c, c₀ none) from Subtype.ext (by rw [aux_sym_9717, hy, aux_sym_177])]
    exact (aux_le_lem_1191 y _).trans ((sz _ (hT m).2 _ y (p m).ζ hy).trans (mul_le_mul (le_abs_self _)
      (by linarith [(aux_sym_4257 m).2.1, aux_sym_9620 m]) (add_nonneg (aux_sym_4257 m).1 (aux_sym_4257 m).2.2.le) (abs_nonneg _)))
  have aux_sym_2745 : ∀ a (h : ∀ m, a ∈ (p m).k), aux_sym_8122 S (fun m => ⟨a, h m⟩) ∈ k₀ := fun a h => u4 _
    (of_number_field_ring_hom_lem_6 k₀ (((aux_sym_157 S.𝒰).comp (Pi.constRingHom ℕ ℂ)).comp (algebraMap (p 0).k ℂ)) ⟨a, h 0⟩)
  have aux_sym_5630 : ∀ m o, aux_sym_3795 M (aux_sym_358 (p m).T) (c₀ o) (aux_sym_2814 (p m).T o) ≠ 0 := fun m o =>
    left_ne_zero_of_mul (aux_sym_2649 (M := M) (hT m).1 o _ ▸ (p m).ne o)
  obtain ⟨n, hn⟩ := aux_sym_2320 g M h4 hM
  choose v v1 v2 using fun m => triv (p m).k
  choose A _ hA using fun m o => hn (aux_sym_358 (p m).T) (hT m).2 (p m).k (c₀ none) (c₀ o) (aux_sym_2814 (p m).T o)
    (fun c => z (.inl (none, c)) m) (fun c => z (.inl (o, c)) m) (v m) 0 (p m).ζ (cn m _ ▸ (p m).ne none) (aux_sym_5630 m o)
    (fun c => ⟨aux_sym_9717 c m, by rw [aux_sym_6799, aux_sym_2649 (hT m).1, aux_sym_2649 (hT m).1, mul_div_mul_right _ _ (AuxNs6879.aux_ne_zero_lem_866 _)], v1 m _⟩)
    le_rfl (v2 m)
  choose 𝒟 W aux_sym_5952 using aux_sym_3864 g M h4 hM {c | (none, c) ∈ Z} (c₀ none)
  let AuxStruct54 : AuxStruct249 S (aux_sym_6554 r) (aux_sym_9078.aux_sym_6119 g M) (aux_sym_9930 r ⊕ Fin D.n) := ⟨k₀, fun o c => z (.inl (o, c)), fun χ => z (.inr χ), Sum.elim e₁ e₂,
    c₀, fun m => ⟨_, (p m).ζ⟩, fun c => z (.inl (none, c)), fun o b c m => A m o b c, W, fun m => AuxNs104 M 𝔲 (p m).T,
    fun m => (p m).t, fun m => complexDef_256 (c₀ none) (p m).T (p m).k⟩
  have L : aux_sym_6097 AuxStruct54 (fun m => (p m).T) 𝒟 := ⟨hT, fun m => (p m).ne, fun o c => hz (.inl (o, c)), fun χ => hz (.inr χ),
    fun χ => (pp χ).1,
    fun _ => rfl, aux_sym_9717, hA, fun m c₁ => aux_sym_5952 c₁ _ (hT m).2 (Set.ext fun c => (cn m c ▸ (p m).aux_sym_1389 (none, c) :))
      fun h => (p m).ne none (((p m).aux_sym_1389 _).2 h), aux_sym_2745 _ fun m => (p m).ζ, aux_sym_6786⟩
  have hg := fun m => card_sum_ne_zero_of_number_field_lem (c₀ := c₀) h0 (p m).aux_sym_8060.2.2 (p m).ne (fun χ => (pp χ).1) (z · m) (hz · m)
  have ge : ∀ j, AuxStruct54.gen j = aux_sym_8122 S (z j) := Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩
  haveI : Nonempty (aux_sym_9078.aux_sym_6119 g M) := ⟨c₀ none⟩
  refine aux_sym_9607 L (L.aux_decl_7 tan aux_sym_2320 h4 hM u1 u4 (fun a ha => aux_sym_8753.le ((IntermediateField.adjoin_le_iff
    (T := k₁.toIntermediateField fun x => aux_sym_10939 x.2)).2 ?_ ha)) ?_
    ⟨fun m => (p m).wt, aux_sym_7125 _ 1 (fun m => (aux_sym_4257 m).2.1) fun m => by linarith [(aux_sym_4257 m).1, (aux_sym_4257 m).2.2, aux_sym_9620 m]⟩
    (fun j m m' h h' => h (((p m).aux_sym_1389 j).2 (((p m').aux_sym_1389 j).1 h'))) (fun _ => rfl) (fun _ => rfl) pp) h0 h_step_41160 aux_sym_3533 flow tan
    (fun a ha => aux_sym_2745 a fun m => bot_le (a := (p m).k.toSubfield) ha) a (fun i => aux_sym_3134 (S := S) (hα · i) ▸ u1.ge (tendsto_nhds_iff_lem_6.2
      (aux_sym_7125 (fun m => aux_sym_9766 (α m i)) 1 (fun m => aux_le_lem_3373 _) fun m => by linarith [(aux_sym_4257 m).1, (aux_sym_4257 m).2.1, (aux_sym_4257 m).2.2, aux_le_lem_1191 (α m) i])))
    fun m Δ Y a1 a2 a3 aux_sym_6438 => aux_lem_27292 𝔞.l.fld_1691 h𝒢 hφ (p m).mem (p m).ne a1 a2 a3 (p m).aux_sym_8474 (fun f hf => ?_) pp
  · rintro _ ⟨j, rfl⟩
    rw [ge]
    exact aux_sym_8753.ge (aux_mem_lem_1613 fun m => (hg m).1 j)
  · by_contra hc
    have t1 : ∀ j, Tendsto (fun m => aux_sym_9766 (z j m) / ht (p m).y) (hyperfilter ℕ) (𝓝 0) := fun j => by
      have a1 : AuxStruct54.gen j ∈ k₀ := not_not.1 (not_exists.1 hc j)
      rw [ge] at a1
      have a2 := (tendsto_nhds_iff_lem_6 (S := S) (z := z j)).1 (u1.le a1)
      exact a2
    have t0 := ((tendsto_finset_sum Finset.univ fun j _ => t1 j).const_mul 4).const_mul
      (Fintype.card (aux_sym_3063 g r M × aux_sym_3063 g r M) : ℝ)
    rw [Finset.sum_const_zero, mul_zero, mul_zero] at t0
    refine absurd (ge_of_tendsto' t0 fun m => ?_) (not_le.2 zero_lt_one)
    refine ((one_le_div (show 0 < ht (p m).y from S.pos m)).2 ((hg m).2 ?_)).trans (le_of_eq ?_)
    · rintro (_ | μ)
      · exact .inl rfl
      by_cases hμ : μ ∈ s
      · exact .inl ((p m).nm μ hμ)
      refine .inr ⟨.inl μ, (he₁ μ).2.1 hμ, ?_⟩
      rintro (_ | μ') h
      · exact .inr rfl
      by_cases hμ' : μ' ∈ s
      · exact .inr ((p m).nm μ' hμ')
      · exact .inl ((he₁ μ).2.2 μ' hμ' fun e => h (congrArg some e))
    · rw [mul_div_assoc, mul_div_assoc, aux_sym_2880.aux_sym_8026 (z · m), Finset.sum_div]
  · have e : ∀ a (T : aux_sym_3628 (g + r)), aeval (Sum.elim a (aux_sym_10007 c₀ (Sum.elim e₁ e₂) T)) (bind₁ (Sum.elim (fun i => X (.inl i))
        fun i => rename (.inr ∘ Sum.map id .inr) (φ i)) f) = aeval (Sum.elim a fun i => aeval (aux_sym_10007 c₀ e₂ T) (φ i)) f := fun a T => by
      rw [aeval_bind₁]
      refine congrArg (aeval · f) (funext (Sum.rec (fun i => aeval_X _ _) fun i => (aeval_rename _ _ _).trans ?_))
      exact congrArg (aeval · _) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))
    exact (aux_sym_6438 _ fun m => (e _ _).trans ((aux_iff_lem_698 (h𝒢 f hf) _ (hφ _ (p m).ne)).2 ((p m).mem.2 f hf))).mono
      fun s u => (e _ _).symm.trans u

end AuxNs1671.aux_sym_6599
