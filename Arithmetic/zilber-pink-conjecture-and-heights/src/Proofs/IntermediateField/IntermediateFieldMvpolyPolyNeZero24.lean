import Proofs.MvPolynomial.MvpolyPolyMatrixEq71
import Proofs.MvPolynomial.MvpolyMatrixDet193

set_option autoImplicit false
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 4
set_option pp.maxSteps 150
noncomputable section
namespace aux_sym_6671.aux_sym_10278.U
open MvPolynomial W.AuxNs3346 aux_sym_7188.A Filter Topology
open W (Int)

theorem aux_lem_31504 {S A : Type} [CommRing S] [IsDomain S] [CharZero S] [CommRing A] [IsDomain A] [Algebra S A] [FaithfulSMul S A]
    [Algebra.IsIntegral S A] (K L : Type) [Field K] [Field L] [Algebra S K] [IsFractionRing S K] [Algebra A L] [IsFractionRing A L]
    [Algebra K L] [Algebra S L] [IsScalarTower S K L] [IsScalarTower S A L] [FiniteDimensional K L] : ∃ ρ : S, ρ ≠ 0 ∧ ∀ ψ : A →+* ℂ,
      ψ (algebraMap S A ρ) ≠ 0 → (∀ ψ' : A →+* ℂ, (∀ x, ψ' (algebraMap S A x) = ψ (algebraMap S A x)) → ψ' = ψ) →
        ∀ f, ∃ p q : S, q ≠ 0 ∧ f * algebraMap S A q = algebraMap S A p := by
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective S K)
  have it : ∀ a : A, IsIntegral S (algebraMap A L a) := fun a => (Algebra.IsIntegral.isIntegral (R := S) a).algebraMap
  let Ω := AlgebraicClosure L
  let em : (L →ₐ[K] Ω) → A →ₐ[S] integralClosure S Ω := fun σ => ((σ.restrictScalars S).comp (IsScalarTower.toAlgHom S A L)).codRestrict
    _ fun a => (it a).map (σ.restrictScalars S)
  let σ₁ := IsScalarTower.toAlgHom K L Ω
  have : ∀ σ, ∃ a, σ ≠ σ₁ → em σ a - em σ₁ a ≠ 0 := fun σ => by
    by_contra! h
    exact (h 0).1 (AlgHom.coe_ringHom_injective (IsFractionRing.ringHom_ext (A := A) fun a =>
      congrArg Subtype.val (sub_eq_zero.1 (h a).2)))
  choose g hg using this
  refine ((Algebra.IsIntegral.isIntegral (R := S) _).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero
    (Finset.prod_ne_zero_iff.2 fun σ (m : σ ∈ Finset.univ.erase σ₁) => hg σ (Finset.ne_of_mem_erase m)))).imp fun ρ =>
      And.imp_right fun ⟨u, hu⟩ ψ h k f => ?_
  letI := (em σ₁).toRingHom.toAlgebra
  haveI : IsScalarTower S A (integralClosure S Ω) := .of_algebraMap_eq fun x => ((em σ₁).commutes x).symm
  obtain ⟨Ψ, hΨ⟩ := lo (algebraMap A (integralClosure S Ω)) (fun b => (Algebra.IsIntegral.isIntegral (R := S) b).tower_top) ψ
    fun a z => by rw [IsFractionRing.to_map_eq_zero_iff.1 ((map_eq_zero σ₁).1 (congrArg Subtype.val z)), map_zero]
  replace hΨ : ∀ a, Ψ (em σ₁ a) = ψ a := hΨ
  rw [← hΨ, AlgHom.commutes, hu, map_mul, mul_ne_zero_iff, map_prod, Finset.prod_ne_zero_iff] at h
  have pr := (Field.primitive_element_iff_algHom_eq_of_eval K Ω (fun _ => IsAlgClosed.splits _) 0 σ₁).2
    fun σ _ => by_contra fun ne => h.1 σ (Finset.mem_erase.2 ⟨Ne.symm ne, Finset.mem_univ _⟩) (by
      rw [map_sub, hΨ, ← k (Ψ.comp (em σ).toRingHom) fun x => (congrArg Ψ (((em σ).commutes x).trans
        ((em σ₁).commutes x).symm)).trans (hΨ _)]
      exact sub_self _)
  rw [IntermediateField.adjoin_zero] at pr
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (pr.ge (IntermediateField.mem_top (x := algebraMap A L f)))
  obtain ⟨⟨p, q⟩, e⟩ := IsLocalization.surj (nonZeroDivisors S) c
  refine ⟨p, q, nonZeroDivisors.coe_ne_zero q, IsFractionRing.injective A L ?_⟩
  rw [map_mul, ← hc, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply S K L,
    IsScalarTower.algebraMap_apply S K L, ← map_mul, e]

attribute [local instance] FractionRing.liftAlgebra in
theorem aux_lem_15407 (S A : Type) [CommRing S] [IsDomain S] [CharZero S] [CommRing A] [IsDomain A] [Algebra S A] [FaithfulSMul S A]
    [Module.Finite S A] : ∃ ρ : S, ρ ≠ 0 ∧ ∀ ψ : A →+* ℂ, ψ (algebraMap S A ρ) ≠ 0 →
      (∀ ψ' : A →+* ℂ, (∀ x, ψ' (algebraMap S A x) = ψ (algebraMap S A x)) → ψ' = ψ) →
        ∀ f, ∃ p q : S, q ≠ 0 ∧ f * algebraMap S A q = algebraMap S A p := aux_lem_31504 (FractionRing S) (FractionRing A)

variable {A σ κ : Type} [Fintype σ] [Fintype κ] {Y : Set A} {w : σ → ℕ} {u : A → σ → ℂ} {ι : κ → σ} {e Δ n k : ℕ}
  {h : MvPolynomial κ ℂ} {z : A → κ → ℂ} {a : A → ℂ} {y : A}

omit [Fintype σ] [Fintype κ] in
theorem eq_of_mvpoly_complex_lem_40 (hw : ∀ i, w (ι i) = 1) (P : MvPolynomial κ ℂ) : aux_decl_194 Y w u (rename ι P) = aux_decl_194 Y 1 (u · ∘ ι) P := by
  rw [aux_decl_194, aux_decl_194, aeval_rename]
  congr 2
  funext i y
  simp [hw]

omit [Fintype σ] in
theorem aux_sym_332 [IsDomain (aux_sym_7723 Y w u)] (hw : ∀ i, w (ι i) = 1) (hd : AuxNs6552 Y 1 (u · ∘ ι) e Δ)
    (all : ∀ T, aux_sym_995 T → (∀ i, aux_sym_3475 Y w u (X (ι i)) ∈ T) → ∀ x, x ∈ T) (q : Fin (e + 1 + 1) → MvPolynomial σ ℂ) :
    ∃ R : MvPolynomial (Fin (e + 1 + 1)) ℂ, R ≠ 0 ∧ aux_sym_3475 Y w u (aeval q R) = 0 := by
  obtain ⟨M, -, m⟩ := proj (τ := Fin (e + 1)) (fun i => aux_sym_3475 Y w u (X (ι i))) ((e + 1) * (Δ * (e + 1) ^ e)) (fun M i => by
    obtain ⟨F, aux_sym_1305, f1, -, f2⟩ := aux_decl_297 hd 1 (fun o => o.elim (X i) (aux_sym_4565 M X)) fun o =>
      o.rec (isHomogeneous_X ℂ i) (of_mvpoly_complex_lem_44 1 M X (isHomogeneous_X ℂ))
    rw [mul_one, show (fun o : Option (Fin (e + 1)) => o.elim 1 fun _ => 1) = 1 from funext fun o => by cases o <;> rfl] at f1
    have := option_aeval_eq_zero_of_mvpoly_lem ((aux_sym_3475 Y w u).comp (rename ι)) (of_complex_lem_267.2 ((eq_of_mvpoly_complex_lem_40 hw _).trans f2))
    simp only [aux_lem_29527, AlgHom.comp_apply, rename_X] at this
    exact ⟨F, aux_sym_1305, f1, this⟩) Finset.univ
  by_contra! c
  have i := (algebraicIndependent_iff.2 fun R z => by_contra fun o => c R o ((comp_aeval_apply q _ R).trans z)).cardinalMk_le_trdeg
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range (aux_sym_4565 M fun i => aux_sym_3475 Y w u (X (ι i))))) (aux_sym_7723 Y w u) :=
    ⟨fun x => (of_alg_hom_subalgebra_lem _ (fun T t s => all T t fun i => m T t s i (Finset.mem_univ i)) _
      (fun j => ⟨⟨_, Algebra.subset_adjoin ⟨j, rfl⟩⟩, rfl⟩) x).isAlgebraic⟩
  rw [← (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ (aux_sym_4565 M fun i => aux_sym_3475 Y w u (X (ι i)))
    ((Cardinal.mk_le_of_injective (Fin.succ_injective _)).trans i)).cardinalMk_eq_trdeg, Cardinal.mk_fin, Cardinal.mk_fin,
    Nat.cast_le] at i
  omega

theorem mvpoly_complex_ne_zero_of_option_lem_2 {u : A → Option κ → ℂ} [IsDomain (aux_sym_7723 Y (aux_sym_8840 k) u)] (all : ∀ T, aux_sym_995 T → (∀ i, aux_sym_3475 Y (aux_sym_8840 k) u (X (some i)) ∈ T) → ∀ x, x ∈ T)
    (m : y ∈ Y) (h0 : eval (u y ∘ some) h ≠ 0) (aux_sym_1952 : ∀ x ∈ aux_sym_10149 Y (aux_sym_8840 k) u, ∀ x' ∈ aux_sym_1100 Y (aux_sym_8840 k) u, eval (x ∘ some) h ≠ 0 →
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
  obtain ⟨x, x1, aux_sym_9368⟩ : ∃ x ∈ aux_sym_10149 Y (aux_sym_8840 k) u, eval x (rename some R * rename some h) ≠ 0 := by
    by_contra! c
    refine mul_ne_zero (fun z => aux_sym_6612 (Subtype.ext z)) (fun z => h0 ?_) ((map_mul Φ _ _).symm.trans ((pi _).2 c))
    simpa [eval_rename] using (pi _).1 z _ ⟨y, m, 1, rfl⟩
  rw [map_mul, mul_ne_zero_iff] at aux_sym_9368
  obtain ⟨ψ, hψ⟩ : ∃ ψ : aux_sym_7723 Y (aux_sym_8840 k) u →+* ℂ, ∀ P, ψ (Φ P) = eval x P := ⟨Φ.toRingHom.liftOfSurjective aux_sym_6786
    ⟨eval x, fun P z => (pi P).1 z x x1⟩, Φ.toRingHom.liftOfRightInverse_comp_apply _ _ _⟩
  obtain ⟨⟨_, P, rfl⟩, ⟨_, Q, rfl⟩, q0, e⟩ := H ψ ((hψ _).trans_ne aux_sym_9368.1) (fun ψ' c => by
    have e2 : ∀ Q, ψ' (Φ (rename some Q)) = eval x (rename some Q) := fun Q => (c ⟨_, Q, rfl⟩).trans (hψ _)
    have aux_sym_7858 : ∀ P, ψ' (Φ P) = eval (fun o => ψ' (Φ (X o))) P := RingHom.congr_fun (ringHom_ext (f := ψ'.comp Φ.toRingHom)
      (g := eval fun o => ψ' (Φ (X o))) (fun c => by
        have := e2 (C c)
        rw [rename_C, eval_C] at this
        exact this.trans (eval_C c).symm) fun o => (eval_X (f := fun o => ψ' (Φ (X o))) o).symm)
    have := aux_sym_1952 x x1 (fun o => ψ' (Φ (X o))) (fun P z => by rw [← aux_sym_7858, (pi P).2 z, map_zero])
      (by rw [← eval_rename]; exact aux_sym_9368.2) (funext fun i => by
        have := e2 (X i)
        rwa [rename_X, eval_X] at this)
    exact RingHom.ext (aux_sym_6786.forall.2 fun P => (aux_sym_7858 P).trans ((congrArg (eval · P) this).trans (hψ P).symm))) (Φ (X none))
  rw [← hΦ]
  exact ⟨P, Q, fun z => q0 (Subtype.ext z), e⟩

theorem aux_sym_10745 {u : A → Option κ → ℂ} [IsDomain (aux_sym_7723 Y (aux_sym_8840 k) u)] (all : ∀ T, aux_sym_995 T → (∀ i, aux_sym_3475 Y (aux_sym_8840 k) u (X (some i)) ∈ T) → ∀ x, x ∈ T)
    (m : y ∈ Y) (h0 : eval (u y ∘ some) h ≠ 0) (aux_sym_1952 : ∀ x ∈ aux_sym_10149 Y (aux_sym_8840 k) u, ∀ x' ∈ aux_sym_1100 Y (aux_sym_8840 k) u, eval (x ∘ some) h ≠ 0 →
      x' ∘ some = x ∘ some → x' = x) : ∃ (i : ℕ) (P Q : MvPolynomial κ ℂ), P.IsHomogeneous (i + k) ∧ Q.IsHomogeneous i ∧
        (∃ y ∈ Y, eval (u y ∘ some) Q ≠ 0) ∧ ∀ y ∈ Y, u y none * eval (u y ∘ some) Q = eval (u y ∘ some) P := by
  obtain ⟨P, Q, q0, e⟩ := mvpoly_complex_ne_zero_of_option_lem_2 all m h0 aux_sym_1952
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

variable [TopologicalSpace A]
variable (w u) in
def AuxNs30 (p : ℂ × A) (o : σ) : ℂ := p.1 ^ w o * u p.2 o
variable (Y w u ι h n) in
def aux_sym_7730 : Prop := ∀ ε > 0, ∃ K ⊆ Y, IsCompact K ∧ ∀ y ∈ Y, ε * ‖u y ∘ ι‖ ^ n ≤ ‖eval (u y ∘ ι) h‖ → ∃ y' ∈ K, ∃ s, u y = AuxNs30 w u (s, y')
variable (Y u ι) in
structure AuxStruct76 (y : A) (π : (Fin e → ℂ) → A) : Prop where
  zero : π 0 = y
  mem : ∀ᶠ v in 𝓝 0, π v ∈ Y
  aux_sym_5420 : ∀ o, AnalyticAt ℂ (fun v => u (π v) o) 0
  aux_sym_8220 : ∀ s : ℂ, s ≠ 0 → Function.Injective (fderiv ℂ (fun v : Fin (e + 1) → ℂ => (s + v 0) • (u (π (Fin.tail v)) ∘ ι)) 0)

omit [Fintype σ] in
theorem continuous_lem_110 (aux_sym_1945 : ContinuousOn u Y) : ContinuousOn (AuxNs30 w u) (Set.univ ×ˢ Y) := continuousOn_pi.2 fun o =>
  (continuousOn_fst.pow _).mul ((continuousOn_pi.1 aux_sym_1945 o).comp continuousOn_snd fun _ m => m.2)
omit [TopologicalSpace A] in
theorem AuxStruct76.aux_sym_4184 {π : (Fin e → ℂ) → A} (c : AuxStruct76 Y u ι y π) (s : ℂ) :
    AnalyticAt ℂ (fun v : Fin (e + 1) → ℂ => AuxNs30 w u (s + v 0, π (Fin.tail v))) 0 ∧
      ∀ᶠ v : Fin (e + 1) → ℂ in 𝓝 0, AuxNs30 w u (s + v 0, π (Fin.tail v)) ∈ aux_sym_10149 Y w u := by
  have p := fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (e + 1) => ℂ) i).analyticAt 0
  have t : AnalyticAt ℂ (fun v : Fin (e + 1) → ℂ => Fin.tail v) 0 := .pi fun i => p i.succ
  exact ⟨.pi fun o => ((analyticAt_const.add (p 0)).pow _).mul ((c.aux_sym_5420 o).comp_of_eq t rfl :),
    (t.continuousAt.eventually c.mem).mono fun v m => ⟨_, m, _, rfl⟩⟩

variable (hw : ∀ i, w (ι i) = 1) (aux_sym_1945 : ContinuousOn u Y) (nz : ∀ y ∈ Y, u y ∘ ι ≠ 0) (hh : h.IsHomogeneous n) (pr : aux_sym_7730 Y w u ι n h)
include hw
omit [Fintype σ] [Fintype κ] [TopologicalSpace A] in
theorem eq_of_complex_lem_727 (s : ℂ) (y : A) : AuxNs30 w u (s, y) ∘ ι = s • (u y ∘ ι) := funext fun i => by simp [AuxNs30, hw]
include aux_sym_1945 nz hh pr
theorem aux_sym_1588 {x : σ → ℂ} (h0 : eval (x ∘ ι) h ≠ 0) : ∃ C ⊆ Set.univ ×ˢ Y, IsCompact C ∧ ∀ᶠ x' in 𝓝 x, x' ∈ aux_sym_10149 Y w u → x' ∈ AuxNs30 w u '' C := by
  have ci : Continuous fun x : σ → ℂ => x ∘ ι := continuous_pi fun i => continuous_apply _
  obtain ⟨ε, e0, e1⟩ := exists_pos_mul_lt (norm_pos_iff.2 h0) (‖x ∘ ι‖ ^ n)
  obtain ⟨K, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := pr ε e0
  obtain ⟨η, aux_sym_5940, aux_sym_9236⟩ := aux_sym_5555.exists_forall_le' (ci.norm.comp_continuousOn (aux_sym_1945.mono aux_sym_5336)) fun y m => norm_pos_iff.2 (nz y (aux_sym_5336 m))
  refine ⟨_, Set.prod_mono (Set.subset_univ _) aux_sym_5336, (isCompact_closedBall 0 ((‖x ∘ ι‖ + 1) / η)).prod aux_sym_5555, ?_⟩
  filter_upwards [((ci.norm.pow n).mul continuous_const).continuousAt.eventually_lt
    ((continuous_eval h).comp ci).norm.continuousAt e1, ci.norm.continuousAt.eventually_lt continuousAt_const (lt_add_one _)]
  rintro _ a b ⟨y, m, s, rfl⟩
  replace a : ‖AuxNs30 w u (s, y) ∘ ι‖ ^ n * ε < ‖eval (AuxNs30 w u (s, y) ∘ ι) h‖ := a
  rw [eq_of_complex_lem_727 hw, show eval (s • _) h = s ^ n * eval _ h from W.AuxNs6544.aux_lem_30646 (RingHom.id ℂ) hh _ _, norm_smul, norm_mul, norm_pow, mul_pow,
    mul_assoc] at a
  obtain ⟨y', m', s', q⟩ := aux_sym_3657 y m ((mul_comm _ _).trans_le (lt_of_mul_lt_mul_left a (by positivity)).le)
  have e : AuxNs30 w u (s * s', y') = AuxNs30 w u (s, y) := funext fun o => by simp only [AuxNs30, q, mul_pow, mul_assoc]
  replace b : ‖AuxNs30 w u (s, y) ∘ ι‖ < _ := b
  rw [← e, eq_of_complex_lem_727 hw, norm_smul] at b
  exact ⟨_, ⟨mem_closedBall_zero_iff.2 ((le_div_iff₀ aux_sym_5940).2 ((mul_le_mul_of_nonneg_left (aux_sym_9236 _ m') (norm_nonneg _)).trans b.le)), m'⟩, e⟩

theorem aux_sym_84 (fl : aux_sym_9078.mvpolyIdealComplexDef_48) [IsDomain (aux_sym_7723 Y w u)] (n0 : n ≠ 0) (hd : AuxNs6552 Y 1 (u · ∘ ι) e Δ)
    (all : ∀ T, aux_sym_995 T → (∀ i, aux_sym_3475 Y w u (X (ι i)) ∈ T) → ∀ x, x ∈ T) (ch : ∀ y ∈ Y, ∃ π : (Fin e → ℂ) → A, AuxStruct76 Y u ι y π) :
    ∀ x ∈ aux_sym_1100 Y w u, eval (x ∘ ι) h ≠ 0 → x ∈ aux_sym_10149 Y w u := fun x m h0 => by
  refine fl σ (RingHom.ker (aux_sym_3475 Y w u)) (rename ι h) (e + 1) (aux_sym_10149 Y w u) (RingHom.ker_isPrime _) (Ideal.ext fun P => aux_iff_lem_883.symm)
    (aux_sym_332 hw hd all) (fun x m h0 => ?_) ?_ x (fun P z => m P (aux_iff_lem_883.1 z)) (by rwa [eval_rename])
  · obtain ⟨C, c1, c2, aux_sym_10146⟩ := aux_sym_1588 hw aux_sym_1945 nz hh pr (x := x) (by rwa [eval_rename] at h0)
    obtain ⟨p, q, rfl⟩ := (c2.image_of_continuousOn ((continuous_lem_110 aux_sym_1945).mono c1)).isClosed.closure_subset
      (mem_closure_iff_frequently.2 ((mem_closure_iff_frequently.1 m).mp aux_sym_10146))
    exact ⟨_, (c1 q).2, _, rfl⟩
  rintro _ ⟨y, m, s, rfl⟩ h0
  obtain ⟨π, c⟩ := ch y m
  obtain ⟨a1, a2⟩ := c.aux_sym_4184 (w := w) s
  obtain ⟨r, aux_sym_6612, hr⟩ := Metric.eventually_nhds_iff_ball.1 (a1.eventually_analyticAt.and a2)
  refine ⟨_, r, aux_sym_6612, show _ = AuxNs30 w u (s, y) from congrArg (AuxNs30 w u) (Prod.ext (add_zero s) c.zero),
    fun v q => (hr v q).1.differentiableAt.differentiableWithinAt,
    fun v v' q => c.aux_sym_8220 s (fun z => h0 ?_) ?_, fun v q => (hr v q).2⟩
  · show eval (AuxNs30 w u (s, y)) _ = 0
    rw [eval_rename, eq_of_complex_lem_727 hw]
    refine (W.AuxNs6544.aux_lem_30646 (RingHom.id ℂ) hh s (u y ∘ ι)).trans ?_
    rw [z, zero_pow n0, zero_mul]
  · have d := (hasFDerivAt_pi.2 fun i => hasFDerivAt_pi'.1 a1.differentiableAt.hasFDerivAt (ι i)).congr_of_eventuallyEq
      (f₁ := fun v => (s + v 0) • (u (π (Fin.tail v)) ∘ ι)) (.of_forall fun v => (eq_of_complex_lem_727 hw (s + v 0) (π (Fin.tail v))).symm)
    rw [d.fderiv]
    exact funext fun i => congrFun q (ι i)

omit hw aux_sym_1945 nz hh pr in
theorem complex_analytic_ne_zero_of_tendsto_lem {π : (Fin e → ℂ) → A} (aux_sym_1945 : ContinuousOn z Y) (nz : ∀ y ∈ Y, z y ≠ 0) (hh : h.IsHomogeneous n) (pr : aux_sym_7730 Y 1 z id n h)
    (aux_sym_4494 : ∀ x ∈ aux_sym_1100 Y 1 z, eval x h ≠ 0 → x ∈ aux_sym_10149 Y 1 z) (m : y ∈ Y) (h0 : eval (z y) h ≠ 0) (c : AuxStruct76 Y z id y π)
    (lc : ∀ y₁ ∈ Y, aux_sym_9078.aux_sym_5591 (z y₁) (z y) → ∃ γ : A → Fin e → ℂ, Tendsto γ (𝓝[Y] y₁) (𝓝 0) ∧ ∀ x ∈ Y, aux_sym_9078.aux_sym_5591 (z x) (z (π (γ x)))) :
    ∃ Φ : (Fin (e + 1) → ℂ) → κ → ℂ, AnalyticAt ℂ Φ 0 ∧ Φ 0 = z y ∧ z y ≠ 0 ∧ Function.Injective (fderiv ℂ Φ 0) ∧
      map Φ (𝓝 0) = 𝓝[aux_sym_1100 Y 1 z] z y := by
  have aux_sym_2758 : ∀ p, AuxNs30 1 z p = p.1 • z p.2 := fun p => eq_of_complex_lem_727 (ι := id) (fun _ => rfl) p.1 p.2
  obtain ⟨a1, a2⟩ := c.aux_sym_4184 (w := 1) 1
  simp only [aux_sym_2758] at a1 a2
  have e0 : (1 + (0 : Fin (e + 1) → ℂ) 0) • z (π (Fin.tail (0 : Fin (e + 1) → ℂ))) = z y := by
    rw [Pi.zero_apply, add_zero, one_smul]; exact congrArg z c.zero
  refine ⟨_, a1, e0, nz y m, c.aux_sym_8220 1 one_ne_zero, le_antisymm (tendsto_nhdsWithin_iff.2
    ⟨a1.continuousAt.tendsto.mono_right (congrArg 𝓝 e0).le, a2.mono fun v q P r => r _ q⟩) fun O o => ?_⟩
  replace o : ∀ᶠ v : Fin (e + 1) → ℂ in 𝓝 0, (1 + v 0) • z (π (Fin.tail v)) ∈ O := o
  obtain ⟨C, c1, c2, aux_sym_10146⟩ := aux_sym_1588 (ι := id) (w := 1) (u := z) (x := z y) (fun _ => rfl) aux_sym_1945 nz hh pr h0
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (nz y m)
  replace hi : z y i ≠ 0 := hi
  have k := c2.eventually_forall_of_forall_eventually (x₀ := z y) (P := fun x p => p ∈ Set.univ ×ˢ Y → AuxNs30 1 z p = x → x ∈ O) fun p q => by
    have aux_sym_1771 := (continuous_lem_110 (w := 1) aux_sym_1945 p (c1 q)).tendsto
    have aux_sym_7584 := (continuousAt_snd (p := (z y, p))).tendsto
    by_cases r : AuxNs30 1 z p = z y
    · obtain ⟨γ, g1, g2⟩ := lc _ (c1 q).2 ⟨p.1, fun s => nz y m (by rw [← r, aux_sym_2758, s, zero_smul]), r.symm.trans (aux_sym_2758 p)⟩
      have t1 : Tendsto (fun p : ℂ × A => γ p.2) (𝓝[Set.univ ×ˢ Y] p) (𝓝 0) :=
        g1.comp (continuousWithinAt_snd.tendsto_nhdsWithin fun _ m => m.2)
      have t2 : Tendsto (fun p : ℂ × A => z (π (γ p.2)) i) (𝓝[Set.univ ×ˢ Y] p) (𝓝 (z y i)) :=
        ((c.aux_sym_5420 i).continuousAt.tendsto.comp t1).mono_right (congrArg (fun x => 𝓝 (z x i)) c.zero).le
      have aux_sym_9222 : Tendsto (fun p : ℂ × A => (Fin.cons (AuxNs30 1 z p i / z (π (γ p.2)) i - 1) (γ p.2) : Fin (e + 1) → ℂ))
          (𝓝[Set.univ ×ˢ Y] p) (𝓝 0) := tendsto_pi_nhds.2 fun j => by
        refine Fin.cases ?_ (fun j => tendsto_pi_nhds.1 t1 j) j
        have := ((tendsto_pi_nhds.1 aux_sym_1771 i).div t2 hi).sub_const 1
        rw [r, div_self hi, sub_self] at this
        exact this
      refine (aux_sym_7584.eventually (eventually_nhdsWithin_iff.1 ((aux_sym_9222.eventually o).and (t2.eventually_ne hi)))).mono fun p a b d => ?_
      obtain ⟨s, s0, f⟩ := g2 _ b.2
      obtain ⟨h1, h2⟩ := a b
      rw [Fin.cons_zero, Fin.tail_cons, add_sub_cancel, aux_sym_2758, f, smul_smul] at h1
      rw [f] at h2
      rw [← d, aux_sym_2758]
      rwa [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_right _ _ (right_ne_zero_of_mul h2),
        div_mul_cancel₀ _ s0] at h1
    · obtain ⟨U, V, u1, aux_sym_8753, d⟩ := t2_separation_nhds r
      exact ((aux_sym_7584.eventually (eventually_nhdsWithin_iff.1 (aux_sym_1771.eventually_mem u1))).and
        ((continuousAt_fst (p := (z y, p))).tendsto.eventually_mem aux_sym_8753)).mono
          fun p a b f => (Set.disjoint_left.1 d (a.1 b) (by rw [f]; exact a.2)).elim
  refine mem_nhdsWithin_iff_eventually.2 ?_
  filter_upwards [k, aux_sym_10146, (continuous_eval h).continuousAt.eventually_ne h0] with x a b d q
  obtain ⟨p, r, f⟩ := b (aux_sym_4494 x q d)
  exact a p r (c1 r) f

end aux_sym_6671.aux_sym_10278.U
