import Proofs.IntermediateField.IntermediateFieldMvpolyPoly14

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091.aux_sym_5369
open aux_sym_9078.aux_sym_3096 MvPolynomial Filter Topology
open aux_sym_9078.aux_sym_6091.aux_sym_5800

variable {σ L : Type} [Field L] [CharZero L] {T : σ → L}

theorem aux_lem_3772 (h : AlgebraicIndependent ℚ T) : aux_sym_3096.aux_sym_907 (AuxNs187 T) (aux_sym_5629 T) :=
  of_ring_hom_subfield_lem_6 h (mem_of_mvpoly_lem_2 _ (aux_sym_2301 T) fun q => SubfieldClass.ratCast_mem _ q)
    fun i => Subfield.subset_closure ⟨X i, aux_eq_lem_2813 i⟩
theorem aux_eq_lem_16560 {F : Type} [Field F] [CharZero F] (φ : aux_sym_4464 T →+* F) (q : ℚ) : val φ (q : L) = q := by
  have := eq_of_mvpoly_ring_hom_lem_27 φ (C q)
  rwa [aux_eq_lem_15771, aux_eq_lem_15771] at this
def aux_sym_8248 {F : Type} [Field F] (φ : aux_sym_4464 T →+* F) (g : L ≃ₐ[AuxNs187 T] L) : aux_sym_4464 T →+* F :=
  φ.comp ((g : L →+* L).restrict (aux_sym_4464 T) (aux_sym_4464 T) fun _ hx => mem_of_ring_hom_lem_7 _ (eq_of_alg_hom_lem_170 g) hx)
theorem of_ring_hom_lem_10 {F : Type} [Field F] (φ : aux_sym_4464 T →+* F) (g : L ≃ₐ[AuxNs187 T] L) {a : L} (h : a ∈ aux_sym_4464 T) :
    val (aux_sym_8248 φ g) a = val φ (g a) := by
  rw [aux_lem_9595 _ h, aux_lem_9595 _ (show g a ∈ aux_sym_4464 T from mem_of_ring_hom_lem_7 (g : L →+* L) (eq_of_alg_hom_lem_170 g) h)]; rfl

theorem aux_sym_8578 (h0 : aux_sym_3096.auxDef_6) [Fintype σ] [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) {κ : Type} [Fintype κ]
    {ξ : κ → L} (hξ : ∀ k, ξ k ∈ aux_sym_4464 T) (φ₀ φ₁ : aux_sym_4464 T →+* ℂ) (h : ∀ i, val φ₁ (T i) = val φ₀ (T i)) :
    ∃ g : L ≃ₐ[AuxNs187 T] L, ∀ k, val φ₁ (g (ξ k)) = val φ₀ (ξ k) := by
  classical
  have := hT.isAlgebraic_field
  have := aux_lem_24799 (K := AuxNs187 T) (L := L)
  let E := IntermediateField.adjoin (AuxNs187 T) (Set.range ξ)
  have : FiniteDimensional (AuxNs187 T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let x : κ → E := fun k => ⟨ξ k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩
  let p : (E →ₐ[AuxNs187 T] L) → Subspace ℚ (κ → ℚ) := fun ι =>
    LinearMap.ker (Fintype.linearCombination ℚ fun k => val φ₁ (ι (x k)) - val φ₀ (ξ k))
  have aux_sym_4233 : ∀ (φ : aux_sym_4464 T →+* ℂ) (c : κ → ℚ) (y : κ → L), (∀ k, y k ∈ aux_sym_4464 T) →
      val φ (∑ k, (c k : L) * y k) = ∑ k, c k • val φ (y k) := fun φ c y hy => by
    rw [sum_lem_4 φ _ fun k _ => mul_mem (aux_mem_lem_207 T _) (hy k)]
    exact Finset.sum_congr rfl fun k _ => by rw [aux_lem_585 φ (aux_mem_lem_207 T _) (hy k), aux_eq_lem_16560, Rat.smul_def]
  obtain ⟨ι, hι⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := p) (Set.eq_univ_of_forall fun c => by
    set u := ∑ k, (c k : L) * ξ k with hu
    have aux_sym_9707 : u ∈ aux_sym_4464 T := sum_mem fun k _ => mul_mem (aux_mem_lem_207 T _) (hξ k)
    let P := (minpoly (AuxNs187 T) u).map (algebraMap (AuxNs187 T) L)
    have aux_sym_10311 : ∀ i, P.coeff i ∈ aux_sym_4464 T := fun i => by
      rw [Polynomial.coeff_map]; exact aux_lem_381 (aux_sym_4464 T) (fun g => mem_of_ring_hom_lem_7 (g : L →+* L) (eq_of_alg_hom_lem_170 g) aux_sym_9707) i
    have aux_sym_9789 : ∀ i, val φ₁ (P.coeff i) = val φ₀ (P.coeff i) := fun i => by
      have := aux_sym_10311 i
      rw [Polynomial.coeff_map] at this ⊢
      obtain ⟨f, hf⟩ := (aux_lem_3772 hT.1).aux_lem_10440 (aux_iff_lem_106.1 this)
      rw [← hf, eq_of_mvpoly_ring_hom_lem_27, eq_of_mvpoly_ring_hom_lem_27, funext h]
    obtain ⟨a, -, aux_sym_5026, va⟩ := (h0 σ L T hT ℂ).2 φ₁ P (val φ₀ u)
      ((minpoly.monic (Algebra.IsIntegral.isIntegral u)).map _) aux_sym_10311 (by
        have e : P.eval u = 0 := by rw [Polynomial.eval_map_algebraMap, minpoly.aeval]
        have := congrArg (val φ₀) e
        rw [Polynomial.eval_eq_sum_range, sum_lem_4 φ₀ _ fun i _ => mul_mem (aux_sym_10311 i) (pow_mem aux_sym_9707 i), aux_sym_290] at this
        rw [← this]
        exact Finset.sum_congr rfl fun i _ => by rw [aux_sym_9789, aux_lem_585 φ₀ (aux_sym_10311 i) (pow_mem aux_sym_9707 i), aux_lem_531 φ₀ aux_sym_9707])
    obtain ⟨g, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic (R := AuxNs187 T) u)
      (x := a) (by rwa [Polynomial.eval_map_algebraMap] at aux_sym_5026)
    refine Set.mem_iUnion.2 ⟨aux_sym_3096.aux_sym_4713 E g, ?_⟩
    have e : g u = ∑ k, (c k : L) * g (ξ k) := by simp [hu]
    rw [e, aux_sym_4233 φ₁ c (fun k => g (ξ k)) fun k => mem_of_ring_hom_lem_7 (g : L →+* L) (eq_of_alg_hom_lem_170 g) (hξ k), hu, aux_sym_4233 φ₀ c _ hξ, ← sub_eq_zero,
      ← Finset.sum_sub_distrib] at va
    simp only [← smul_sub] at va
    exact va)
  obtain ⟨g, hg⟩ := alg_hom_eq_of_intermediate_field_lem_6 E ι
  refine ⟨g, fun k => ?_⟩
  have : (Pi.single k 1 : κ → ℚ) ∈ p ι := hι ▸ Submodule.mem_top
  rw [LinearMap.mem_ker, Fintype.linearCombination_apply_single, one_smul, sub_eq_zero, ← hg] at this
  exact this

theorem complex_continuous_of_mvpoly_lem_3 (f : MvPolynomial σ ℚ) : Continuous fun w : σ → ℂ => aux_sym_5629 w f := by
  induction f using MvPolynomial.induction_on with
  | C q => simpa using continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, aux_eq_lem_2813]; exact hp.mul (continuous_apply i)
theorem norm_le_of_complex_lem_187 {p : Polynomial ℂ} (hp : p.Monic) {x : ℂ} (h : p.IsRoot x) :
    ‖x‖ ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ + 1 := by
  have := (h.norm_lt_cauchyBound hp.ne_zero).le
  rw [Polynomial.cauchyBound, hp.leadingCoeff, nnnorm_one, div_one] at this
  have b : (Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖₊ :=
    Finset.sup_le fun i hi => Finset.single_le_sum (f := fun i => ‖p.coeff i‖₊) (fun _ _ => zero_le) hi
  simpa using NNReal.coe_le_coe.2 (this.trans (add_le_add_left b 1))

theorem aux_sym_10587 (h0 : aux_sym_3096.auxDef_6) : auxDef_13882 := by
  intro σ κ _ _ L _ _ _ T hT ξ φ₀ hξ W hW
  choose φ hφ using (h0 σ L T hT ℂ).1
  refine Filter.mem_iff_ultrafilter.2 fun 𝒰 h𝒰 => ?_
  have aux_sym_2926 : ∀ a : aux_sym_4464 T, ∃ x, Tendsto (fun w => φ w a) 𝒰 (𝓝 x) := fun a => by
    obtain ⟨p, hp, e⟩ := aux_iff_lem_106.1 a.2
    have c : Continuous fun w : σ → ℂ => ∑ i ∈ Finset.range p.natDegree, ‖aux_sym_5629 w (p.coeff i)‖ + 1 :=
      (continuous_finsetSum _ fun i _ => (complex_continuous_of_mvpoly_lem_3 _).norm).add continuous_const
    obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ) (∑ i ∈ Finset.range p.natDegree,
      ‖aux_sym_5629 (fun i => val φ₀ (T i)) (p.coeff i)‖ + 1 + 1)).ultrafilter_le_nhds (𝒰.map fun w => φ w a)
      (le_principal_iff.2 ((((c.tendsto _).eventually_lt_const (lt_add_one _)).filter_mono h𝒰).mono fun w hw => by
        have r := aux_sym_8601 (φ w) a.2 e
        rw [funext (hφ w), aux_sym_12, ← Polynomial.eval_map] at r
        have := norm_le_of_complex_lem_187 (hp.map _) r
        simp only [hp.natDegree_map, Polynomial.coeff_map] at this
        exact mem_closedBall_zero_iff.2 (this.trans hw.le)))
    exact ⟨x, hx⟩
  choose f hf using aux_sym_2926
  let φ₁ : aux_sym_4464 T →+* ℂ :=
    { toFun := f
      map_one' := tendsto_nhds_unique (hf 1) (by simpa using tendsto_const_nhds)
      map_zero' := tendsto_nhds_unique (hf 0) (by simpa using tendsto_const_nhds)
      map_mul' := fun a b => tendsto_nhds_unique (hf (a * b)) (by simpa using (hf a).mul (hf b))
      map_add' := fun a b => tendsto_nhds_unique (hf (a + b)) (by simpa using (hf a).add (hf b)) }
  have lim : ∀ a ∈ aux_sym_4464 T, Tendsto (fun w => val (φ w) a) 𝒰 (𝓝 (val φ₁ a)) := fun a ha => by
    simp only [aux_lem_9595 _ ha]; exact hf _
  obtain ⟨g, hg⟩ := aux_sym_8578 h0 hT hξ φ₀ φ₁ fun i => tendsto_nhds_unique (lim _ (aux_sym_1568 T i)) (by
    simp only [hφ]; exact ((continuous_apply i).tendsto _).mono_left h𝒰)
  have : Tendsto (fun w k => val (aux_sym_8248 (φ w) g) (ξ k)) 𝒰 (𝓝 fun k => val φ₀ (ξ k)) := tendsto_pi_nhds.2 fun k => by
    simp only [of_ring_hom_lem_10 _ g (hξ k), ← hg]
    exact lim _ (mem_of_ring_hom_lem_7 (g : L →+* L) (eq_of_alg_hom_lem_170 g) (hξ k))
  exact mem_of_superset (this hW) fun w hw => ⟨_, fun i => by rw [of_ring_hom_lem_10 _ g (aux_sym_1568 T i), eq_of_alg_hom_lem_170, hφ], hw⟩

end aux_sym_9078.aux_sym_6091.aux_sym_5369
