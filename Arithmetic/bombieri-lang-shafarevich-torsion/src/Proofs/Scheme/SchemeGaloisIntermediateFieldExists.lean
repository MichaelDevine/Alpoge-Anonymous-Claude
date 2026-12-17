import Proofs.Scheme.SchemeMvpolyRingHomNeZero
import Proofs.Scheme.SchemeMvpolyRingHom2
import Proofs.Scheme.SchemeGaloisIntermediateFieldEq
import Proofs.MvPolynomial.MvpolyPolyMatrixNeZero3
import Proofs.MvPolynomial.MvpolyMatrixRingHom20
import Proofs.Matrix.MatrixRingHomComplexDefs2
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLe6
import Proofs.Scheme.SchemeNumberFieldSubmoduleNonempty

namespace aux_sym_9917.J

open Matrix AuxNs1944 aux_sym_2950 aux_sym_2950.T aux_sym_1701 AuxNs2092.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : AuxStruct297}
  {e : aux_sym_4014 →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}

open CategoryTheory AlgebraicGeometry Limits AuxNs372 MonoidalCategory CartesianMonoidalCategory MonObj in
theorem exists_of_ring_hom_lem_4 {F k G J : Type} [Field F] [Field k] [IsAlgClosed k] [CharZero k] (i : F →+* k)
    (hi : ∀ z : k, IsAlgebraic i.fieldRange z) [Finite J] [AddCommGroup G] {x : G → J → k}
    (h : aux_sym_4958 x) (ρ : AuxNs1944.aux_sym_34 (Set.range i) → G →+ G)
    (hρ : ∀ g a, ∃ c : k, (fun j => g.1 (x a j)) = c • x (ρ g a)) (law : Sub (RingHom.id k) x) :
    ∃ (A : AuxNs4256 F) (c : AuxStruct9 A.X J) (Θ : AuxNs372.aux_sym_3628 A i ≃+ G), ∀ P, c.aux_sym_6738 P.aux_decl_92 (x (Θ P)) := by
  let _ := i.toAlgebra
  have : CharZero F := i.charZero
  have : Algebra.IsAlgebraic F k := ⟨fun z => (hi z).ringHom_of_comp_eq
    i.rangeRestrictFieldEquiv.symm (RingHom.id k) (RingEquiv.injective _) (RingHom.ext fun y =>
      congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply y))⟩
  have : IsAlgClosure F k := ⟨inferInstance, this⟩
  have : IsGalois F k := IsAlgClosure.isGalois F k
  let f : (k ≃ₐ[F] k) → AuxNs1944.aux_sym_34 (Set.range i) := fun g => ⟨g.toRingEquiv, by
    rintro _ ⟨y, rfl⟩
    exact g.commutes y⟩
  have aux_sym_10448 : ∀ g a, ∃ u : k, u ≠ 0 ∧ (fun j => g.1 (x a j)) = u • x (ρ g a) :=
    fun g a => (hρ g a).imp fun u hu => ⟨fun z => h.ne a (funext fun j => by
      simpa [z] using congrFun hu j), hu⟩
  have aux_sym_1850 : ∀ (g : k ≃ₐ[F] k) a, ρ (f g) (ρ (f g.symm) a) = a := fun g a => by
    obtain ⟨u, -, hu⟩ := aux_sym_10448 (f g.symm) a
    obtain ⟨v, -, aux_sym_6589⟩ := aux_sym_10448 (f g) (ρ (f g.symm) a)
    refine (h.inj _ _ (g u * v) (funext fun j => ?_)).symm
    have := congrArg g (congrFun hu j)
    rw [Pi.smul_apply, smul_eq_mul, map_mul] at this
    rw [mul_smul, ← aux_sym_6589]
    exact (g.apply_symm_apply _).symm.trans this
  have aux_sym_8367 : ∀ (g : k ≃ₐ[F] k) a, ∃ u : k, u ≠ 0 ∧ (fun j => g (x (ρ (f g.symm) a) j)) = u • x a :=
    fun g a => by
      have := aux_sym_10448 (f g) (ρ (f g.symm) a)
      rwa [aux_sym_1850] at this
  obtain ⟨X, _, _, c, θ, h₁, -⟩ := scheme_mvpoly_iff_lem_3 (k := F) h fun g a => ⟨_, hρ (f g) a⟩
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  obtain ⟨_, _⟩ := of_scheme_lem_21 X X
  obtain ⟨_, _⟩ := of_scheme_lem_21 (X ⊗ X) X
  have aux_sym_6281 : ∀ (T : Over (Spec (.of F))) [LocallyOfFiniteType T.hom],
      auxDef_4963 ((·.left) '' (Set.univ : Set (spec i ⟶ T))) := fun T _ => by
    rw [Set.image_univ]
    exact aux_decl_413 _ T
  have aux_sym_11000 := alg_hom_of_galois_ring_hom_lem (k := F) law fun g a => ⟨(ρ (f g.symm) a.1, ρ (f g.symm) a.2), fun j => by
    fin_cases j
    · exact aux_sym_8367 g a.1
    · exact aux_sym_8367 g a.2, by
    simpa only [← map_sub] using (aux_sym_8367 g (a.1 - a.2)).imp fun _ h => h.2⟩
  obtain ⟨s, hs⟩ := aux_lem_83 c (aux_sym_6281 (X ⊗ X))
    (fun P => θ.symm (θ (P.1 ≫ fst X X) - θ (P.1 ≫ snd X X))) fun P =>
      (le_of_scheme_lem_64 h₁ ![fst X X, snd X X] aux_sym_11000 P.1).imp fun _ a => a.imp fun _ b => ⟨b.1, fun Q => b.2 Q.1⟩
  obtain ⟨z, hz⟩ : ∃ z : 𝟙_ (Over (Spec (.of F))) ⟶ X, θ (toUnit _ ≫ z) = 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne 0)
    choose y hy using fun l => IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := F)
      (x 0 l / x 0 j)).2 fun g => by
        obtain ⟨u, u0, hu⟩ := aux_sym_10448 (f g) 0
        rw [map_div₀]
        rw [map_zero] at hu
        exact (congrArg₂ (· / ·) (congrFun hu l) (congrFun hu j)).trans (mul_div_mul_left _ _ u0))
    have a := h₁ (θ.symm 0)
    rw [Equiv.apply_symm_apply] at a
    obtain ⟨Q, -, hQ⟩ := AuxStruct9.aux_sym_6738.aux_sym_188 c (RingHom.id F) (algebraMap F k) (P := θ.symm 0)
      (x := y) (a.smul.2 ⟨(Units.mk0 _ hj)⁻¹, funext fun i => by
        simp [hy, div_eq_inv_mul, Units.smul_def]⟩)
    have w : Q.left ≫ X.hom = 𝟙 _ := (Over.w Q).trans (Spec.map_id _)
    refine ⟨Over.homMk Q.left w, ?_⟩
    rw [show toUnit _ ≫ Over.homMk Q.left w = θ.symm 0 from Over.OverMorphism.ext hQ,
      Equiv.apply_symm_apply]
  obtain ⟨grp, hg⟩ := aux_eq_lem_16407 θ s z (fun P Q => by
      rw [hs ⟨lift P Q, trivial⟩, Equiv.apply_symm_apply, lift_fst, lift_snd]) hz
    (fun f g e => aux_eq_lem_244 (aux_sym_6281 X) fun P _ => e P) fun f g e => aux_eq_lem_244 (aux_sym_6281 _) fun P _ => e P
  exact ⟨⟨X, grp, inferInstance, inferInstance⟩, c, ⟨Additive.toMul.trans θ, hg⟩, h₁⟩

open MvPolynomial in
theorem ring_hom_complex_eq_of_norm_lem {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype J] {Λ : AddSubgroup E} {X : E → J → ℂ} (h : aux_sym_5356 (RingHom.id ℂ) Λ X) :
    ∃ (A : AuxNs4256 ℂ) (c : AuxStruct9 A.X J) (u : E →+ AuxNs372.aux_sym_3628 A (RingHom.id ℂ)), Function.Surjective u ∧
      u.ker = Λ ∧ ∀ z, c.aux_sym_6738 (u z).aux_decl_92 (X z) := by
  have o : ∀ z : E, ∃ c : ℂ, c ≠ 0 ∧ X z = c • X (z : E ⧸ Λ).out := fun z =>
    ((h.inj _ _).2 (QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq' _).symm)).imp
      fun c e => ⟨fun k => h.ne z (by simp [e, k]), e⟩
  have v : ∀ p : MvPolynomial J ℂ, (∀ (a : E ⧸ Λ) (c : ℂ), eval (c • X a.out) p = 0) →
      ∀ z (c : ℂ), eval (c • X z) p = 0 := fun p k z c => by
    obtain ⟨d, -, e⟩ := o z
    rw [e, smul_smul, k]
  obtain ⟨A, c, Θ, k⟩ := exists_of_ring_hom_lem_4 (G := E ⧸ Λ) (x := fun a => X a.out) (RingHom.id ℂ)
    (fun z => isAlgebraic_algebraMap (⟨z, z, rfl⟩ : (RingHom.id ℂ).fieldRange))
    ⟨fun _ => h.ne _, fun a b c e => by
      rw [← a.out_eq', ← b.out_eq']
      exact QuotientAddGroup.eq_iff_sub_mem.2 ((h.inj _ _).1 ⟨c, e⟩), fun y hy H => by
      obtain ⟨z, c, e⟩ := h.aux_decl_184 hy fun p d hp k => H p fun a c =>
        (eval_eq_of_mvpoly_ring_hom_lem_19 hp (RingHom.id ℂ) c _).trans (by rw [k, mul_zero])
      obtain ⟨d, -, e'⟩ := o z
      exact ⟨z, c * d, by rw [e, mul_smul, ← e']⟩, fun p q H => by
      by_contra! k
      obtain ⟨⟨a, c, aux_sym_5336⟩, b, d, aux_sym_5555⟩ := k
      obtain ⟨z, -, c, -, -, e⟩ := h.aux_sym_4779 ⟨_, c, aux_sym_5336⟩ ⟨_, d, aux_sym_5555⟩
      exact e (v _ H z c)⟩ (fun _ => AddMonoidHom.id _)
    (fun g a => ⟨1, funext fun j => (g.2 _ ⟨_, rfl⟩).trans (one_mul _).symm⟩) fun a₀ => by
      obtain ⟨p, d, p1, p2, aux_sym_838⟩ := h.aux_sym_8186 (J := Fin 2) (.proj 0 - .proj 1)
        (fun z k => sub_mem (k 0) (k 1)) fun j => (![a₀.1, a₀.2] j).out
      refine ⟨p, d, p1, p2, fun a => ?_⟩
      obtain ⟨c, e⟩ := aux_sym_838 fun j => (![a.1, a.2] j).out
      obtain ⟨c', -, e'⟩ := o (a.1.out - a.2.out)
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at e'
      exact ⟨c * c', e.trans (by rw [mul_smul, ← e']; rfl)⟩
  refine ⟨A, c, Θ.symm.toAddMonoidHom.comp (QuotientAddGroup.mk' Λ),
    Θ.symm.surjective.comp (QuotientAddGroup.mk'_surjective Λ), AddSubgroup.ext fun z =>
      Θ.symm.map_eq_zero_iff.trans (QuotientAddGroup.eq_zero_iff z), fun z => ?_⟩
  obtain ⟨d, d0, e⟩ := o z
  have := k (Θ.symm z)
  rw [Θ.apply_symm_apply] at this
  exact this.smul.2 ⟨Units.mk0 d d0, e⟩

theorem aux_lem_25804 (h : aux_sym_4990 Ω) (k : ∀ a, aux_sym_5201 Ω a ∈ Λ ↔ a ∈ aux_sym_5109 g) : AuxNs420 Λ := by
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  rw [← hP] at k
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_, top_unique ?_⟩
  · refine isOpen_induced_iff.2 ⟨{z | ‖P.symm z‖ < 1}, isOpen_lt (by fun_prop) continuous_const,
      Set.ext fun ⟨z, hz⟩ => ⟨fun e => ?_, fun e => by simp [show z = 0 from congrArg Subtype.val e]⟩⟩
    obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨l, rfl⟩ := aux_sym_4814.aux_sym_9014.1 ((k a).1 hz)
    have e' : ‖aux_sym_5846 l‖ < 1 := by simpa using e
    have z : ∀ n : ℤ, ‖(n : ℝ)‖ < 1 → (n : ℝ) = 0 := fun n c => by
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at c
      simp [c]
    exact Subtype.ext (P.map_eq_zero_iff.2 (Prod.ext
      (funext fun i => z _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e'))
      (funext fun i => z _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e'))))
  · rw [← (((Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))).map P.toLinearEquiv).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i | i, rfl⟩ <;> refine (k _).2 (aux_sym_4814.aux_sym_9014.2 ?_)
    · exact ⟨(Pi.single i 1, 0), by ext j <;> simp [aux_sym_5846, Pi.single_apply]⟩
    · exact ⟨(0, Pi.single i 1), by ext j <;> simp [aux_sym_5846, Pi.single_apply]⟩

open CategoryTheory in
theorem exists_of_complex_lem_47 (h : aux_sym_4990 Ω) (σ : RingAut ℂ) : ∃ Λ G, aux_sym_2711 Ω σ Λ (aux_sym_5109 g) G := by
  obtain ⟨Λ, k, aux_sym_4982⟩ := ring_hom_complex_iff_lem_7 h
  obtain ⟨A, c, u₀, u1, rfl, aux_sym_10939⟩ := ring_hom_complex_eq_of_norm_lem aux_sym_4982
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  obtain ⟨n, ⟨C⟩⟩ := AuxNs372.aux_sym_5868.aux_exists_lem_282 A
  obtain ⟨u, hu, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := AuxNs372.aux_sym_5868.submodule_complex_le_of_ring_hom_lem_2 C (σ : ℂ →+* ℂ)
  let m := AuxNs372.aux_sym_3628.map A (i := RingHom.id ℂ) (σ : ℂ →+* ℂ) rfl
  have m1 : Function.Injective m := AuxNs372.injective_of_ring_hom_lem_3 A _ rfl
  have aux_sym_1112 : Function.Surjective m := fun Q =>
    ⟨AuxNs372.aux_sym_3628.map A (σ.symm : ℂ →+* ℂ) (RingHom.ext σ.symm_apply_apply) Q, AuxNs372.aux_sym_3628.ext (by
      change AuxNs372.schemeRingHomDef_27 _ ≫ AuxNs372.schemeRingHomDef_27 _ ≫ Q.aux_decl_92 = Q.aux_decl_92
      rw [← CategoryTheory.Category.assoc, ← AlgebraicGeometry.Spec.map_comp,
        ← CommRingCat.ofHom_comp, RingEquiv.comp_symm, CommRingCat.ofHom_id,
        AlgebraicGeometry.Spec.map_id, CategoryTheory.Category.id_comp])⟩
  have km : (m.comp u₀).ker = u₀.ker := AddSubgroup.ext fun z => map_eq_zero_iff m m1
  obtain rfl : n = g := by
    have a := (AuxNs372.aux_sym_856.card_eq_of_submodule_complex_lem_2 hu aux_sym_5336 aux_sym_5555 two_ne_zero).2
    have b := (AuxNs372.aux_sym_856.card_eq_of_submodule_complex_lem_2 (u := m.comp u₀) (aux_sym_1112.comp u1) (km ▸ (aux_lem_25804 h k).1)
      (km ▸ (aux_lem_25804 h k).2) two_ne_zero).2
    have := Nat.pow_right_injective le_rfl (a.symm.trans b)
    simpa using this
  let ψ := (m.comp u₀).comp (P : V (Fin n) →+ Fin n → ℂ)
  refine ⟨u.ker, (u.comp (.fst _ _)).eqLocus (ψ.comp (.snd _ _)), h, ⟨aux_sym_5336, aux_sym_5555⟩,
    ⟨le_rfl, 1, one_ne_zero, fun l hl => by rwa [one_smul]⟩,
    fun z => (((aux_sym_1112.comp u1).comp P.surjective) (u z)).imp fun _ => Eq.symm, fun a => hu (ψ a),
    fun z => ?_, fun a => ?_, fun x => ?_⟩
  · exact ⟨fun e => Eq.trans e ψ.map_zero, fun e => Eq.trans e ψ.map_zero.symm⟩
  · rw [← k, ← km, ← hP]
    exact ⟨fun e => Eq.trans (Eq.symm e) u.map_zero, fun e => u.map_zero.trans (Eq.symm e)⟩
  obtain ⟨y, j, hj, -⟩ := c.aux_sym_4273 (u x).aux_decl_92
  refine ⟨fun z b => AuxNs372.ev (u z).aux_decl_92 (c.U j) (c.t j b), ?_⟩
  filter_upwards [(aux_sym_3657 x _ (c.t j j) hj).1] with z hz
  refine ⟨differentiableAt_pi.2 fun b => (aux_sym_3657 z _ (c.t j b) hz).2, fun a e => ?_⟩
  have e' : (u z).aux_decl_92 = AuxNs372.schemeRingHomDef_27 (σ : ℂ →+* ℂ) ≫ (u₀ (P a)).aux_decl_92 := congrArg AuxNs372.aux_sym_3628.aux_decl_92 e
  have := (e' ▸ (aux_sym_10939 (P a)).map c (σ : ℂ →+* ℂ)).aux_sym_7565 c j
  rw [h.aux_eq_lem_3278, ← hP]
  generalize ex _ = t
  refine ⟨σ t * σ (aux_sym_7047 4 Ω (P a) j), funext fun b => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, map_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact congrArg _ (this.2 (this.1.1 hz) b)

end aux_sym_9917.J
