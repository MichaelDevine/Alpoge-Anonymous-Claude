import Proofs.MvPolynomial.MvpolyMatrixFinrank27

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

section
variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ}
theorem aux_lem_31831 (θ : A → κ → ℂ) (c₀ : κ) (a : A) : F.aux_sym_138 θ c₀ a = (θ a c₀)⁻¹ • θ a := by
  ext c; simp [F.aux_sym_138, div_eq_inv_mul]
theorem ne_zero_of_mvpoly_complex_lem_4 {𝒯 : Finset (Finset κ)} (hm : F.AuxNs400 X θ 𝒯) (hd : F.mvpolyComplexCoeffDef_7 θ F.aux_sym_4014 X) {x : κ → ℂ} {c₀ : κ}
    (h1 : x c₀ = 1) (hT : ∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) (hr : ∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k →
      Over F.aux_sym_4014 P → (∀ τ ∈ X, eval (θ τ) P = 0) → eval x P = 0) : ∃ q ∈ X, θ q c₀ ≠ 0 ∧ F.aux_sym_138 θ c₀ q = x := by
  obtain ⟨q, hq, s, hs, e⟩ := hm.image x (fun h => by simp [h] at h1) hT fun k P hP h0 => by
    refine Submodule.span_induction (p := fun Q _ => eval x Q = 0) (fun Q h => hr k Q h.1 h.2.1 h.2.2) (map_zero _)
      (fun _ _ _ _ a b => by rw [map_add, a, b, add_zero]) (fun c _ _ a => by rw [smul_eval, a, mul_zero]) (hd k P hP h0)
  have h2 : s * θ q c₀ = 1 := by rw [← h1, e]; rfl
  refine ⟨q, hq, right_ne_zero_of_mul_eq_one h2, ?_⟩
  rw [aux_lem_31831, e, (eq_inv_of_mul_eq_one_left h2)]
theorem prod_mem_of_complex_finset_lem_3 {σ : Type} (K : Subfield ℂ) (T : Finset σ) : Over K (∏ i ∈ T, MvPolynomial.X i : MvPolynomial σ ℂ) :=
  aux_iff_lem_10.2 ⟨∏ i ∈ T, MvPolynomial.X i, by simp⟩
theorem AuxNs6773.aux_sym_82 {x : ℕ → κ → ℂ} {ξ : κ → ℂ} (h : AuxNs6773 K 𝒰 x ξ) {P : MvPolynomial κ ℂ} (hP : Over K P) :
    eval ξ P ≠ 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), eval (x m) P ≠ 0 := by
  rw [Ne, h P hP]; exact Ultrafilter.eventually_not.symm
theorem ne_zero_of_complex_eventually_lem {𝒯 : Finset (Finset κ)} (hm : F.AuxNs400 X θ 𝒯) (hd : F.mvpolyComplexCoeffDef_7 θ F.aux_sym_4014 X) (hK : F.aux_sym_4014 ≤ K) {p : ℕ → A}
    (hp : ∀ m, p m ∈ X) {c₀ : κ} {T : Finset κ} (hT : T ∈ 𝒯)
    (ev : ∀ᶠ m in (𝒰 : Filter ℕ), θ (p m) c₀ ≠ 0 ∧ ∏ i ∈ T, θ (p m) i ≠ 0) {ξ : κ → ℂ}
    (h : AuxNs6773 K 𝒰 (fun m => F.aux_sym_138 θ c₀ (p m)) ξ) : ∃ q ∈ X, θ q c₀ ≠ 0 ∧ F.aux_sym_138 θ c₀ q = ξ := by
  refine ne_zero_of_mvpoly_complex_lem_4 hm hd ?_ ⟨T, hT, ?_⟩ fun k P a b c => (h P fun m => hK (b m)).2 (Eventually.of_forall fun m => ?_)
  · have := (h (MvPolynomial.X c₀ - 1) (aux_iff_lem_10.2 ⟨MvPolynomial.X c₀ - 1, by simp⟩)).2
      (ev.mono fun m y => by simp [F.aux_sym_138, y.1])
    simpa [sub_eq_zero] using this
  · have := (h.aux_sym_82 (prod_mem_of_complex_finset_lem_3 K T)).2 (ev.mono fun m y => by
      simp only [map_prod, eval_X, F.aux_sym_138]
      exact Finset.prod_ne_zero_iff.2 fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 y.2 i hi) y.1)
    simpa only [map_prod, eval_X] using this
  · simp only [aux_lem_31831, aux_lem_5346 a, c _ (hp m), mul_zero]
theorem eventually_filter_ne_zero_of_finset_lem [Fintype κ] {𝒯 : Finset (Finset κ)} (hm : F.AuxNs400 X θ 𝒯) (𝒰 : Ultrafilter ℕ) {p : ℕ → A} (hp : ∀ m, p m ∈ X) :
    ∃ c₀, ∃ T ∈ 𝒯, ∀ᶠ m in (𝒰 : Filter ℕ), θ (p m) c₀ ≠ 0 ∧ ∏ i ∈ T, θ (p m) i ≠ 0 := by
  obtain ⟨c₀, -, h1⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun c m => θ (p m) c ≠ 0)
    Set.finite_univ).1 (Eventually.of_forall fun m => (Function.ne_iff.1 (hm.ne _ (hp m))).imp fun _ h => ⟨trivial, h⟩)
  obtain ⟨T, hT, h2⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun T m => ∏ i ∈ T, θ (p m) i ≠ 0)
    𝒯.finite_toSet).1 (Eventually.of_forall fun m => hm.aux_sym_4076 _ (hp m))
  exact ⟨c₀, T, hT, h1.and h2⟩
theorem eventually_filter_iff_of_mvpoly_lem_3 {κ' : Type} {p : ℕ → A} {q : A} {c₀ : κ} (h : AuxNs6773 K 𝒰 (fun m => F.aux_sym_138 θ c₀ (p m)) (F.aux_sym_138 θ c₀ q))
    (h0 : θ q c₀ ≠ 0) {P : MvPolynomial κ' ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (o : Over K P) (π : κ' → κ)
    {t : κ' → ℂ} (ht : ∀ i, t i ∈ K) : eval (fun i => θ q (π i) * t i) P = 0 ↔
      ∀ᶠ m in (𝒰 : Filter ℕ), eval (fun i => θ (p m) (π i) * t i) P = 0 := by
  have e : ∀ a, θ a c₀ ≠ 0 → (eval (fun i => F.aux_sym_138 θ c₀ a (π i) * t i) P = 0 ↔ eval (fun i => θ a (π i) * t i) P = 0) :=
    fun a ha => by
      have : (fun i => F.aux_sym_138 θ c₀ a (π i) * t i) = (θ a c₀)⁻¹ • fun i => θ a (π i) * t i := by
        ext i; simp only [F.aux_sym_138, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, aux_lem_5346 hP, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero ha))]
  have ev : ∀ᶠ m in (𝒰 : Filter ℕ), θ (p m) c₀ ≠ 0 :=
    ((h.aux_sym_82 (mvpoly_complex_of_subfield_lem_2 K c₀)).1 (by simp [F.aux_sym_138, h0])).mono fun m y z => by simp [F.aux_sym_138, z] at y
  have := h.aux_decl_5 (fun i => MvPolynomial.X (π i) * C (t i)) (fun i => (mvpoly_complex_of_subfield_lem_2 K _).mul (mvpoly_complex_of_subfield_lem (ht i))) P o
  simp only [map_mul, eval_X, eval_C] at this
  rw [← e q h0, this]
  exact eventually_congr (ev.mono fun m y => e _ y)
theorem aux_lem_16031 {𝓕 : Set (A → ℂ)} (hN : F.AuxStruct322 X 𝓕) {T : Set (A → ℂ)} (hT : T ⊆ 𝓕) :
    ∃ s ⊆ T, s.Finite ∧ ∀ τ ∈ X, (∀ f ∈ s, f τ = 0) → ∀ f ∈ T, f τ = 0 := by
  obtain ⟨Y, ⟨s, hs, hf, rfl⟩, hm⟩ := hN.wf {Y | ∃ s ⊆ T, s.Finite ∧ Y = {τ ∈ X | ∀ f ∈ s, f τ = 0}}
    ⟨_, ∅, Set.empty_subset _, Set.finite_empty, rfl⟩ (by rintro _ ⟨s, hs, -, rfl⟩; exact ⟨s, hs.trans hT, rfl⟩)
  refine ⟨s, hs, hf, fun τ h h' f hf' => ?_⟩
  have := hm (y := {τ ∈ X | ∀ f' ∈ insert f s, f' τ = 0}) ⟨_, Set.insert_subset hf' hs, hf.insert f, rfl⟩
    fun τ h => ⟨h.1, fun f' h' => h.2 f' (Or.inr h')⟩
  exact (this ⟨h, h'⟩).2 f (Or.inl rfl)
end

theorem aux_lem_23681 (G : AuxStruct184) (k : aux_sym_6675) (b : aux_sym_10213) : subfieldComplexEventuallyDef := by
  intro g r M c 𝒯 hg K 𝒰 p hK hQ hp
  obtain ⟨⟨h_step_53088, hm⟩, hd⟩ := b.aux_sym_4840 g r M c 𝒯 hg
  refine ⟨fun p' hp' => ?_, fun 𝔲 D => ⟨fun q hq c₀ h0 h => ⟨hq, fun f hf => ?_⟩, fun q h => ⟨?_, fun q' h' => h.aux_eq_lem_3253 h'⟩⟩⟩
  · obtain ⟨c₀, T, hT, ev⟩ := eventually_filter_ne_zero_of_finset_lem hm 𝒰 hp
    obtain ⟨h_step_49064, T', hT', aux_sym_6025⟩ := eventually_filter_ne_zero_of_finset_lem hm 𝒰 hp'
    obtain ⟨ξ, hξ⟩ := (k.aux_sym_4465 _ K 𝒰 (fun m => Sum.elim (F.aux_sym_138 (co M) c₀ (p m)) (F.aux_sym_138 (co M) h_step_49064 (p' m))) hK).1
    obtain ⟨q, a1, a2, a3⟩ := ne_zero_of_complex_eventually_lem hm hd hQ hp hT ev (hξ.comp Sum.inl)
    obtain ⟨q', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := ne_zero_of_complex_eventually_lem hm hd hQ hp' hT' aux_sym_6025 (hξ.comp Sum.inr)
    refine ⟨q, a1, q', aux_sym_8407, c₀, h_step_49064, a2, aux_sym_6691, ?_⟩
    rw [a3, aux_sym_5404]
    convert hξ using 1
    ext (_ | _) <;> rfl
  · obtain ⟨e, P, h1, h2, rfl⟩ := ((b.aux_sym_10487 g r M c 𝒯 hg 𝔲 D).2.1 K).1 hf
    simpa using eventually_filter_iff_of_mvpoly_lem_3 h h0 h1 h2 id (t := fun _ => 1) fun _ => K.one_mem
  · obtain ⟨s, s1, s2, aux_sym_7098⟩ := aux_lem_16031 (D.aux_sym_3806 G) (T := {f ∈ F.mvpolyComplexCoeffDef_14 D.θ K | f q = 0})
      fun f hf => aux_sym_10542 _ (Set.subset_univ _) hf.1
    exact ((eventually_all_finite s2).2 fun f hf => (h.2 f (s1 hf).1).1 (s1 hf).2).mono fun m y =>
      ⟨hp m, fun f hf h0 => aux_sym_7098 _ (hp m) y f ⟨hf, h0⟩⟩

theorem subfield_complex_mem_of_finset_lem_2 (s : Finset ℂ) : ∃ (n : ℕ) (κ : Fin n → ℂ) (K : Subfield ℂ), AlgebraicIndependent ℚ κ ∧
    IsAlgClosed K ∧ Countable K ∧ (∀ j, κ j ∈ K) ∧ (∀ t ∈ K, IsAlgebraic (Subfield.closure (Set.range κ)) t) ∧
    (s : Set ℂ) ⊆ K := by
  obtain ⟨I, hI⟩ := (AlgebraicIndependent.matroid ℚ ℂ).exists_isBasis (s : Set ℂ) (Set.subset_univ _)
  obtain ⟨h1, h2, h3⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 hI
  have := (s.finite_toSet.subset h2).fintype
  let e := (Fintype.equivFin I).symm
  have hr : Set.range (fun j => (e j : ℂ)) = I := by
    rw [show (fun j => (e j : ℂ)) = Subtype.val ∘ e from rfl, Set.range_comp, e.range_eq_univ]; simp
  have hc : Countable (Subfield.closure I) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max I).trans (max_le Cardinal.mk_le_aleph0 le_rfl)
  have hs : ∀ x ∈ Algebra.adjoin ℚ I, x ∈ Subfield.closure I := fun x hx =>
    Algebra.adjoin_induction (fun x h => Subfield.subset_closure h) (fun q => SubfieldClass.ratCast_mem _ q)
      (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) hx
  refine ⟨_, fun j => e j, (algebraicClosure (Subfield.closure I) ℂ).toSubfield, h1.comp e e.injective,
    (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed,
    ((Algebraic.countable (Subfield.closure I) ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype,
    fun j => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨_, Subfield.subset_closure (e j).2⟩ : Subfield.closure I)),
    fun t ht => by rw [hr]; exact mem_algebraicClosure_iff.1 ht, fun t ht => mem_algebraicClosure_iff.2 ?_⟩
  obtain ⟨P, hP, h⟩ := h3 t ht
  let f : Algebra.adjoin ℚ I →+* Subfield.closure I := (Algebra.adjoin ℚ I).val.toRingHom.codRestrict _ fun x => hs x x.2
  have hf : Function.Injective f := fun a b e => Subtype.ext (congrArg Subtype.val e :)
  exact ⟨P.map f, (Polynomial.map_ne_zero_iff hf).2 hP, by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact h⟩

theorem aux_lem_29963 (G : AuxStruct184) (l : aux_sym_3875) (b : aux_sym_10213) (aux_sym_10150 : subfieldComplexEventuallyDef) (em : auxDef_4593) : auxDef_2580 := by
  intro cls st aux_sym_9011 g
  refine AuxNs1460.mono (AuxNs1460.aux_decl_400 (b.fld_134 g) (AuxNs1460.aux_decl_400 (b.fld_2600 g) (AuxNs1460.aux_decl_400 (b.fld_2453 g) (AuxNs1460.aux_decl_400 (em g) (aux_sym_9011 g))))) ?_
  rintro M hM ⟨⟨c, 𝒯, hg⟩, mu, al, em, core⟩ r 𝔲 D V hV hc
  by_contra hinf
  have hs : D.Spec := (al r 𝔲 D).1
  obtain ⟨s, aux_sym_6151⟩ := ((G.f.fld_560 _ _ (aux_sym_10858 g r) D.θ).1 V hV.1).1
  obtain ⟨n, κ, K, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, aux_sym_7150⟩ := subfield_complex_mem_of_finset_lem_2 s
  have aux_sym_3048 : F.aux_sym_223 (aux_sym_10858 g r) (F.mvpolyComplexCoeffDef_14 D.θ K) V := of_complex_lem_416 (Subfield.closure_le.2 aux_sym_7150) aux_sym_6151
  have VX : V ⊆ aux_sym_10858 g r := by obtain ⟨T, -, rfl⟩ := aux_sym_3048; exact fun _ h => h.1
  have aux_sym_3199 := G.f.fld_1557 _ _ _ D.θ D.𝒯 D.model
  have aux_sym_10135 := b.aux_sym_10487 g r M c 𝒯 hg
  have sub : ∀ T ∈ aux_sym_10858 g r, F.auxDef_14139 (aux_sym_10858 g r) D.aux_sym_4243 (D.aux_decl_367 K T) := fun T hT => (aux_sym_3199.2 (aux_sym_10135 𝔲 D).1 K aux_sym_5555 T hT).1
  let W := Set.Infinite.natEmbedding _ hinf
  have opt : ∀ m, ∀ T ∈ V, (W m).1 ⊆ D.aux_decl_367 K T → D.aux_sym_4047 (D.aux_decl_367 K T) ≤ D.aux_sym_4047 (W m).1 → (W m).1 = D.aux_decl_367 K T :=
    fun m T hT h1 h2 => by
      by_contra aux_sym_8036
      exact absurd ((W m).2.2.2 _ (sub T (VX hT)) (h1.ssubset_of_ne aux_sym_8036) (aux_lem_18486 aux_sym_3048 hT)) (not_lt.2 h2)
  choose p p1 p2 using fun m => aux_sym_3199.1 (W m).1 K (W m).2.1 (Set.countable_coe_iff.1 aux_sym_3657)
  have aux_sym_1632 : ∀ m, p m ∈ V := fun m => (W m).2.2.1 (p1 m)
  have hp : ∀ m, p m ∈ aux_sym_10858 g r := fun m => VX (aux_sym_1632 m)
  have h_step_35953 : ∀ m, (W m).1 = D.aux_decl_367 K (p m) := fun m => opt m _ (aux_sym_1632 m) (p2 m) (by
    have e1 : D.aux_sym_4047 (W m).1 = D.aux_sym_3558 (D.aux_sym_251 (p m)) - D.aux_sym_3558 (W m).1 :=
      ((G.f.fld_2746 _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs).2.1 K aux_sym_5555 _ (hp m)).2 _ (p1 m) (p2 m)
    have e2 : D.aux_sym_3558 (W m).1 ≤ D.aux_sym_3558 (D.aux_decl_367 K (p m)) := D.aux_lem_17863 G (p2 m)
    rw [e1, AuxNs462.aux_eq_lem_8918 G hs K (hp m)]
    omega)
  have pl := aux_sym_10150 g r M c 𝒯 hg K (hyperfilter ℕ) p aux_sym_3657 (le_of_complex_lem_46 K) hp
  obtain ⟨q₀, hq₀, h_step_48536, -, c₀, h_step_15014, n0, -, h_step_52586⟩ := pl.1 p hp
  have aux_sym_8568 : AuxNs6773 K (hyperfilter ℕ) (fun m => F.aux_sym_138 (co M) c₀ (p m)) (F.aux_sym_138 (co M) c₀ q₀) := h_step_52586.comp Sum.inl
  have h_step_9690 := ((pl.2 𝔲 D).1 q₀ hq₀ c₀ n0 aux_sym_8568).aux_sym_208 aux_sym_3048 (Eventually.of_forall aux_sym_1632)
  let φ : AuxNs4330 r ℚ →ₗ[ℚ] AuxNs4330 (r + n) ℚ :=
    { toFun := fun S => (aux_decl_271 r n)ᵀ * S * aux_decl_271 r n
      map_add' := fun _ _ => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ => by simp }
  have hu : ∀ S', S' ∈ 𝔲.map φ ↔ ∃ S ∈ 𝔲, S' = (aux_decl_271 r n)ᵀ * S * aux_decl_271 r n := fun S' =>
    ⟨fun ⟨S, a, e⟩ => ⟨S, a, e.symm⟩, fun ⟨S, a, e⟩ => ⟨S, a, e.symm⟩⟩
  obtain ⟨𝔮, T₀, a1, a2, a3, aux_sym_6438⟩ := (st _ _ _ _ _ hc D.symm).2.2.2 n _ hu
  obtain ⟨D'⟩ := mu (r + n) _ (aux_mem_lem_2757 l a2 a1.2.1)
  obtain ⟨γ, hγ, aux_sym_6480⟩ := aux_sym_6438 q₀ ⟨h_step_9690, hq₀⟩
  have hq := aux_sym_9938 G l (aux_sym_9218 l hγ) hq₀
  obtain ⟨t, t0, aux_sym_4369⟩ := (((b.aux_sym_9596 g r M c 𝒯 hg).mem γ).1 hγ).2 q₀ hq₀
  generalize aux_sym_47 γ.1 q₀ = q at aux_sym_6480 hq aux_sym_4369
  have n1 : co M q c₀ ≠ 0 := by rw [aux_sym_4369]; exact mul_ne_zero t0 n0
  have aux_sym_5656 : F.aux_sym_138 (co M) c₀ q₀ = F.aux_sym_138 (co M) c₀ q := by
    ext i; simp only [F.aux_sym_138, aux_sym_4369, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ t0]
  rw [aux_sym_5656] at aux_sym_8568
  have lim := (pl.2 𝔲 D).1 q hq c₀ n1 aux_sym_8568
  have hw : ∀ (k : ℕ) j, ∃ w, ex (w / 2) = κ j + k := fun k j => by
    have h0 : κ j + k ≠ 0 := fun h => aux_sym_5336.transcendental j (by
      rw [eq_neg_of_add_eq_zero_left h]; exact (isAlgebraic_nat k).neg)
    refine ⟨Complex.log (κ j + k) / (Real.pi * I), ?_⟩
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [ex, ← Complex.exp_log h0, Complex.exp_log h0]
    convert Complex.exp_log h0 using 2
    field_simp
  choose w hw using hw
  obtain ⟨e1, e2⟩ := em r 𝔲 D n _ D' κ hu aux_sym_5336 K w aux_sym_5555 aux_sym_9236 aux_sym_4183 hw
  obtain ⟨k, hk⟩ := (e2 q hq).2
  obtain ⟨π, τ, h_step_44369, h_step_3313⟩ := e1 k
  have lim' : D'.AuxNs6770 F.aux_sym_4014 (hyperfilter ℕ) (fun m => aux_sym_240 (p m) (w k)) (aux_sym_240 q (w k)) := ⟨(h_step_3313 q hq).1, fun f hf => by
    obtain ⟨e, P, h1, h2, rfl⟩ := ((b.aux_sym_10487 g (r + n) M c 𝒯 hg _ D').2.1 F.aux_sym_4014).1 hf
    have x := eventually_filter_iff_of_mvpoly_lem_3 aux_sym_8568 n1 h1 (fun m => le_of_complex_lem_46 K (h2 m)) π h_step_44369
    simp only [funext (h_step_3313 q hq).2, fun m => funext (h_step_3313 _ (hp m)).2]
    exact x⟩
  have cS := AuxNs462.of_scheme_lem_475 G (al _ _ D').1 (⟨𝔮, T₀, a1, a2, rfl⟩ : D'.aux_sym_1043 _)
  have key := core _ _ D' _ _ _ (fun m => (h_step_3313 _ (hp m)).1) lim'
    ((st _ _ _ _ _ a3 D'.symm).1 _ (aux_lem_18486 cS (aux_mem_lem_2483 _ (a1.aux_lem_26489.2 (aux_sym_6480 _)))))
  have aux_sym_8177 : ∀ T ∈ aux_sym_10858 g r, D.aux_sym_3558 (D.aux_decl_367 K T) = aux_sym_332 K (D.θ T) := fun T hT => (((aux_sym_10135 𝔲 D).2.1 K).2.2 T hT).2.2.1 aux_sym_5555
  have fin : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (W m).1 = D.aux_decl_367 K q := by
    filter_upwards [key, ((pl.2 𝔲 D).2 q lim).1] with m x y
    refine opt m q (lim.aux_sym_208 aux_sym_3048 (Eventually.of_forall aux_sym_1632)) (by rw [h_step_35953]; exact aux_lem_18486 (aux_lem_14958 _ _ _ _) y) ?_
    rw [finrank_eq_lem_67 G l (al _ _ D') (h_step_3313 q hq).1, finrank_eq_lem_67 G l (al _ _ D') (h_step_3313 _ (hp m)).1] at x
    obtain ⟨aux_sym_2778, -⟩ := (e2 q hq).1 k
    obtain ⟨y2, h_step_28263⟩ := (e2 _ (hp m)).1 k
    have aux_sym_9215 := AuxNs462.finrank_eq_lem_9 l (al r 𝔲 D) hq
    have h_step_20990 := AuxNs462.finrank_eq_lem_9 l (al r 𝔲 D) (hp m)
    rw [h_step_35953, AuxNs462.aux_eq_lem_8918 G hs K hq, AuxNs462.aux_eq_lem_8918 G hs K (hp m), aux_sym_8177 q hq, aux_sym_8177 _ (hp m)]
    omega
  refine Set.Finite.notMem_hyperfilter (Set.Subsingleton.finite fun m hm m' hm' => ?_) fin
  exact W.injective (Subtype.ext (hm.trans hm'.symm))
end aux_sym_2832
