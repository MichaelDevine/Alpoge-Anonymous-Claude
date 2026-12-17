import Proofs.MvPolynomial.MvpolyPolyMatrix230
import Proofs.MvPolynomial.MvpolyPolyMatrixLe28
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix69
import Proofs.Matrix.MatrixSubgroupComplex13
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.aux_sym_8648
open MvPolynomial hiding funext
open Matrix Complex aux_sym_6671.Z.AuxNs34 aux_sym_6671.aux_sym_2962.K
open aux_sym_6671.L (aux_sym_7426 aux_eq_lem_4990 aux_lem_25823 aux_lem_31058 aux_lem_8125 aux_eq_lem_15563)
open aux_sym_6671.aux_sym_2902 (aux_sym_10111 aux_sym_3653 aux_sym_6724 aux_sym_6933 aux_lem_1067)
open aux_sym_6671.aux_sym_10665 (auxDef_10560 aux_sym_4497)
open aux_sym_6671.aux_sym_10665.P (aux_sym_10006 aux_sym_10662 aux_sym_324)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_2962 (aux_sym_120)
open aux_sym_9078.F (aux_sym_4243 aux_sym_138)
variable {D : AuxStruct54} {Γ Γ' : Subgroup (aux_sym_5527 D.n)} {M N k j : ℕ} {f : aux_sym_3583 D.n ℝ → ℂ} {g g' : aux_sym_5046 D.n ℝ} {β γ δ : aux_sym_5527 D.n}
  {x y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} {B : Set (aux_sym_3583 D.n ℝ)}

theorem aux_sym_8744 (D : AuxStruct54) (Γ : Subgroup (aux_sym_5527 D.n)) : AuxStruct114 (aux_sym_98 D Γ) :=
  ⟨fun c => ⟨(aux_sym_10006 D).algebraMap_mem c, fun _ _ _ _ => by rw [pow_zero, one_mul]⟩,
    fun k => ⟨(aux_sym_10006 D).zero_mem, fun _ _ _ _ => (mul_zero _).symm⟩,
    fun k f a g b => ⟨(aux_sym_10006 D).add_mem a.1 b.1, fun γ c y m => by rw [Pi.add_apply, Pi.add_apply, a.2 γ c y m, b.2 γ c y m, mul_add]⟩,
    fun j k f a g b => ⟨(aux_sym_10006 D).mul_mem a.1 b.1, fun γ c y m => by
      rw [Pi.mul_apply, Pi.mul_apply, a.2 γ c y m, b.2 γ c y m]; ring⟩⟩
theorem aux_subset_lem_152 (h : Γ ≤ Γ') : aux_sym_98 D Γ' k ⊆ aux_sym_98 D Γ k := fun f a => ⟨a.1, fun γ c => a.2 γ (h c)⟩
theorem exists_of_complex_lem_8 {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯} (h : D.Base M θ 𝒯) : ∃ k₀, MvpolyComplexFinsetStruct D.X θ 𝒯 (aux_sym_98 D (D.aux_sym_5807 M)) k₀ :=
  h.full.imp fun k a => ⟨aux_sym_8744 _ _, ⟨h.model, a.1, fun i => by
    have := (a.2 1 fun y => θ y i).2 ⟨_, isHomogeneous_X ℂ i, fun y _ => (eval_X _).symm⟩
    rw [mul_one] at this
    exact this⟩, fun j f b => (a.2 j f).1 b⟩
theorem aux_lem_25487 (h : D.auxDef_5201 B) (n : B.Nonempty) : AuxNs4805 (aux_sym_98 D Γ) B := ⟨n, fun _ _ f a g b => h f g a.1.1 b.1.1⟩
theorem aux_mem_lem_2483 (h : y ∈ B) : y ∈ aux_sym_1032 Γ B := ⟨1, one_mem _, y, h, (aux_sym_324 y).symm⟩
theorem aux_mem_lem_725 (h : y ∈ D.X) : y ∈ D.aux_sym_179 U y := ⟨h, by rw [sub_self]; exact zero_mem _⟩
theorem aux_eq_zero_lem_156 (h : f ∈ aux_sym_98 D Γ k) (b : B ⊆ D.X) (z : ∀ y ∈ B, f y = 0) : ∀ y ∈ aux_sym_1032 Γ B, f y = 0 := by
  rintro _ ⟨γ, a, y, m, rfl⟩
  rw [h.2 γ a y (b m), z y m, mul_zero]
theorem aux_lem_28807 (h : γ ∈ D.aux_sym_5807 M) : γ ∈ D.aux_sym_5807 1 := aux_sym_10111 (one_dvd M) h
theorem aux_mem_lem_469 (b : β ∈ D.aux_sym_5807 N) (h : γ ∈ D.aux_sym_5807 M) : β * γ * β⁻¹ ∈ D.aux_sym_5807 M :=
  (aux_iff_lem_611 (mul_mem (aux_lem_28807 b) (aux_lem_28807 h)) (aux_lem_28807 b)).2 (by simpa only [mul_one, Units.val_mul] using aux_sym_6724 (aux_sym_6933 (A := β.1)) (aux_sym_8451 h))
theorem aux_eq_lem_6913 (h : γ ∈ D.aux_sym_5807 3) (h' : δ ∈ D.aux_sym_5807 3) (m : y ∈ D.X) (e : aux_sym_47 γ y = aux_sym_47 δ y) : γ = δ :=
  inv_mul_eq_one.1 (congrArg Subtype.val (aux_sym_10665.P.aux_decl_202 aux_lem_8125 dvd_rfl m ⟨γ⁻¹ * δ, mul_mem (inv_mem h) h'⟩
    (by rw [aux_sym_10662, ← e, aux_sym_3653])))
theorem aux_sym_5990 (M0 : 0 < M) (h : D.aux_sym_5807 M ≤ Γ) (h' : Γ' ≤ D.aux_sym_5807 N) : ∃ (Q : Type) (_ : Fintype Q) (r : Q → aux_sym_5527 D.n),
    (∀ q, r q ∈ Γ') ∧ (∀ γ ∈ Γ', ∃ q, γ * (r q)⁻¹ ∈ Γ) ∧ ∀ q q', r q * (r q')⁻¹ ∈ Γ → q = q' := by
  haveI : NeZero M := ⟨M0.ne'⟩
  have k : ∀ q q' : Γ' ⧸ Γ.subgroupOf Γ', q.out.1⁻¹ * q'.out.1⁻¹⁻¹ ∈ Γ → q = q' := fun q q' a => by
    rw [inv_inv] at a
    exact q.out_eq'.symm.trans ((QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 a)).trans q'.out_eq')
  haveI := Finite.of_injective (fun q : Γ' ⧸ Γ.subgroupOf Γ' => (q.out.1⁻¹).1.map (Int.castRingHom (ZMod M))) fun q q' e =>
    k q q' (h ((aux_iff_lem_611 (h' (inv_mem q.out.2)) (h' (inv_mem q'.out.2))).2 (aux_lem_1067.2 e)))
  refine ⟨_, Fintype.ofFinite _, fun q => q.out.1⁻¹, fun q => inv_mem q.out.2, fun γ c =>
    ⟨QuotientGroup.mk (⟨γ, c⟩⁻¹ : Γ'), ?_⟩, k⟩
  have := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1
    (QuotientGroup.out_eq' (QuotientGroup.mk (⟨γ, c⟩⁻¹ : Γ') : Γ' ⧸ Γ.subgroupOf Γ')).symm)
  rw [inv_inv] at this ⊢
  exact this
theorem aux_ne_zero_lem_1138 (aux_sym_10261 : auxDef_369) (al : auxDef_9491) (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) (h : D.aux_sym_5787 U x) (m : y ∈ D.X) (n : y ∉ aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 U x)) :
    ∃ j, ∃ f ∈ aux_sym_98 D (D.aux_sym_5807 M) j, (∀ z ∈ aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 U x), f z = 0) ∧ f y ≠ 0 := by
  obtain ⟨r, θ, 𝒯, b⟩ := aux_sym_10261 D M M0 aux_sym_7414
  obtain ⟨K, G⟩ := exists_of_complex_lem_8 b
  obtain ⟨_, ⟨d, P, p, -, rfl⟩, a⟩ := (aux_iff_lem_658.1 (al D M _ θ 𝒯 M0 aux_sym_7414 b U x h).1.1).2 y m n
  exact ⟨_, _, aux_decl_80 G.aux_sym_8744 G.aux_sym_5355.2.2 p, a⟩
theorem aux_sym_8248 (b : β ∈ D.aux_sym_5807 N) (h : D.aux_sym_5787 U x) : ∃ U', D.aux_sym_5787 U' (aux_sym_47 β x) ∧ aux_sym_47 β '' D.aux_sym_179 U x = D.aux_sym_179 U' (aux_sym_47 β x) := by
  have := L.aux_lem_25332 D D _ U x (aux_lem_10051 b) h
  rw [show aux_sym_4062 (aux_sym_5088 β) *ᵥ x = aux_sym_47 β x from aux_eq_lem_7574 β x, aux_sym_122.aux_eq_lem_9447] at this
  exact ⟨_, this.1, this.2.1⟩

theorem aux_lem_17013 (aux_sym_10261 : auxDef_369) (al : auxDef_9491) (aux_sym_5336 : aux_sym_9078.F.AuxNs249) (aux_sym_5555 : aux_sym_9078.F.AuxNs452) (aux_sym_6806 : aux_sym_9078.F.aux_sym_8323) (aux_sym_10256 : F.aux_sym_3740) : auxDef_3543 := by
  intro D M w r z Δ U x E h
  obtain ⟨-, M0, aux_sym_7414, aux_sym_6643, -⟩ := E.pos
  obtain ⟨_, θ, 𝒯, b⟩ := aux_sym_10261 D M M0 aux_sym_7414
  obtain ⟨K, G⟩ := exists_of_complex_lem_8 b
  obtain ⟨s, d⟩ := al D M _ θ 𝒯 M0 aux_sym_7414 b U x h
  obtain ⟨c₀, n⟩ := Function.ne_iff.1 (b.model.ne x h.1)
  have h_step_35227 : x ∈ D.aux_sym_179 U x := aux_mem_lem_725 h.1
  obtain ⟨J, aux_sym_5952⟩ := ((aux_sym_5336 _ _ (((aux_sym_5555 _ _ _ θ 𝒯 b.model).2 c₀).1 _ s ⟨x, aux_mem_lem_2483 h_step_35227, n⟩).1).1 _).1
    (d.symm.trans ((aux_sym_6806 _ _ _ θ 𝒯 b.model).2 _ c₀ s ⟨x, aux_mem_lem_2483 h_step_35227, n⟩)).le
  have ir := (aux_sym_10256 D U x h).2.2.2.2.2.2.2.1
  have aux_sym_768 : D.aux_sym_179 U x ⊆ D.X := fun _ a => a.1
  generalize D.aux_sym_179 U x = B at *
  generalize D.aux_sym_5355 U x = e at *
  obtain ⟨ε, hε⟩ : ∃ ε : aux_sym_3583 D.n ℝ → aux_sym_10006 D →ₐ[ℂ] ℂ, ∀ y f, ε y f = f.1 y :=
    ⟨fun y => (Pi.evalAlgHom ℂ (fun _ => ℂ) y).comp (aux_sym_10006 D).val, fun _ _ => rfl⟩
  have pr : (⨅ y ∈ B, RingHom.ker (ε y)).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun a => one_ne_zero
    ((map_one _).symm.trans (Ideal.mem_iInf.1 (Ideal.mem_iInf.1 a x) h_step_35227)), fun {f g} a => by
      simp only [Ideal.mem_iInf, RingHom.mem_ker, hε] at a ⊢
      exact ir _ _ f.2.1 g.2.1 a⟩
  obtain ⟨R, _, _, _, π, hπ⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℂ R) (π : aux_sym_10006 D →ₐ[ℂ] R),
      ∀ f, π f = 0 ↔ ∀ y ∈ B, ε y f = 0 := ⟨_, _, Ideal.Quotient.isDomain _, _, Ideal.Quotient.mkₐ ℂ (⨅ y ∈ B, RingHom.ker (ε y)),
        fun f => Ideal.Quotient.eq_zero_iff_mem.trans (by simp only [Ideal.mem_iInf, RingHom.mem_ker])⟩
  have e1 : ∀ {σ : Type} (u : σ → aux_sym_10006 D) y P, ε y (aeval u P) = eval (fun i => (u i).1 y) P := fun u y P =>
    (comp_aeval_apply u (ε y) P).trans (congrArg (aeval · P) (funext fun i => hε y _))
  have e2 : ∀ {σ : Type} (u : σ → aux_sym_10006 D) P, aeval (π ∘ u) P = π (aeval u P) := fun u P => (comp_aeval_apply u π P).symm
  obtain ⟨I, hI⟩ := mvpoly_complex_eq_zero_of_poly_lem_3 (π ∘ fun i => ⟨_, (E.aux_sym_4243 i).1⟩) (π ∘ fun i : Fin (e + 1) => ⟨_, b.aux_sym_5811 (Fin.cons (α := fun _ => _) c₀ J i)⟩)
    aux_sym_6643 G.aux_sym_5355.2.1 (fun m P p a => by
      simp only [e2, hπ, e1] at a
      have q : ∀ u : Fin (e + 1) → ℂ, u 0 ≠ 0 → eval (fun i => u (Fin.succ i) / u 0) (aeval (Fin.cons 1 MvPolynomial.X) P :
          MvPolynomial (Fin e) ℂ) = (u 0)⁻¹ ^ m * eval u P := fun u n =>
        (comp_aeval_apply _ (aeval _) P).trans ((congrArg (aeval · P) (funext (Fin.cases
          ((map_one _).trans (inv_mul_cancel₀ n).symm) fun i => (aeval_X _ i).trans (div_eq_inv_mul _ _)))).trans (aux_sym_43 p _ u))
      have z := aux_sym_5952 (aeval (Fin.cons 1 MvPolynomial.X) P) (by
        rintro _ ⟨y, ⟨m, n⟩, rfl⟩
        exact (eval_rename _ _ _).trans ((q (fun i => θ y (Fin.cons (α := fun _ => _) c₀ J i)) n).trans (mul_eq_zero_of_right _
          (aux_eq_zero_lem_156 (aux_decl_80 G.aux_sym_8744 (fun i => G.aux_sym_5355.2.2 (Fin.cons (α := fun _ => _) c₀ J i)) p) aux_sym_768 a y m))))
      refine (mul_eq_zero.1 (MvPolynomial.funext fun u => ?_ : MvPolynomial.X 0 * P = 0)).resolve_left (X_ne_zero _)
      rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_left]
      exact fun n => (mul_eq_zero.1 ((q u n).symm.trans (by rw [z, map_zero]))).resolve_left (pow_ne_zero _ (inv_ne_zero n)))
    fun i => by
      obtain ⟨P, p1, p2, aux_sym_838⟩ := E.int M K _ M0 (mul_comm K w ▸ aux_sym_9569 G.aux_sym_8744 (G.aux_sym_5355.2.2 (Fin.cons (α := fun _ => _) c₀ J i)) w)
      refine ⟨P, p1, fun m => (p2 m).1, ?_⟩
      rw [Function.comp_apply, ← map_pow, show (aeval (π ∘ _)).toRingHom = π.toRingHom.comp (aeval _).toRingHom from
        RingHom.ext (e2 _)]
      refine (Polynomial.hom_eval₂ P _ π.toRingHom _).symm.trans ((hπ _).2 fun y m =>
        (Polynomial.hom_eval₂ P _ (ε y).toRingHom _).trans (Eq.trans ?_ (aux_sym_838 y (aux_sym_768 m))))
      exact congrArg₂ (P.eval₂ · ·) (RingHom.ext (e1 _ y)) (hε y _)
  exact ⟨I, fun m P p a => hI m P p ((e2 (fun i => ⟨_, (E.aux_sym_4243 (I i)).1⟩) P).trans ((hπ _).2 fun y m => (e1 _ y P).trans (a y m)))⟩

variable (cn : auxDef_10560)
include cn
theorem aux_eq_lem_7745 (a : aux_sym_4497 D g) (a' : aux_sym_4497 D g') (c : γ ∈ D.aux_sym_5807 N) (e : g * aux_sym_7426 ℝ γ = aux_sym_7426 ℝ δ * g')
    (h : ∀ y ∈ D.X, f (aux_sym_47 δ y) = D.aux_sym_9256 (δ.1.map Int.cast) y ^ k * f y) (m : y ∈ D.X) :
    aux_sym_120 D g k f (aux_sym_47 γ y) = D.aux_sym_9256 (γ.1.map Int.cast) y ^ k * aux_sym_120 D g' k f y := by
  have z : ∀ γ : aux_sym_5527 D.n, (aux_sym_7426 ℝ γ).map ofReal = γ.1.map (Int.cast : ℤ → ℂ) := fun γ => Matrix.ext fun _ _ => ofReal_intCast _
  have e0 := congrArg (fun A => A.map ofRealHom) e
  simp only [Matrix.map_mul] at e0
  have e1 := ((aux_sym_7843 cn (aux_lem_27576 cn c) m).2 _).symm.trans ((congrArg (D.aux_sym_9256 · y) e0).trans ((aux_sym_7843 cn a' m).2 _))
  have e2 : D.aux_sym_9256 (g.map ofReal) (aux_sym_47 γ y) * D.aux_sym_9256 (γ.1.map Int.cast) y =
      D.aux_sym_9256 (δ.1.map Int.cast) (g' *ᵥ y) * D.aux_sym_9256 (g'.map ofReal) y := by rw [← z, ← z]; exact e1
  have aux_sym_7858 : g *ᵥ aux_sym_47 γ y = aux_sym_47 δ (g' *ᵥ y) :=
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) e).trans (mulVec_mulVec _ _ _).symm)
  unfold aux_sym_120
  rw [aux_sym_7858, h _ (a'.2 y m), mul_div_assoc', div_eq_div_iff (pow_ne_zero _ (aux_sym_7843 cn a (aux_sym_3705 c m)).1)
    (pow_ne_zero _ (aux_sym_7843 cn a' m).1), mul_right_comm, ← mul_pow, ← e2, mul_pow]
  ring
theorem aux_lem_10364 (a : aux_sym_4497 D g) (m : y ∈ D.X) : aux_sym_120 D g k f y = 0 ↔ f (g *ᵥ y) = 0 :=
  div_eq_zero_iff.trans (or_iff_left (pow_ne_zero _ (aux_sym_7843 cn a m).1))
theorem aux_lem_9302 (ch : aux_sym_298.auxDef_11976) : auxDef_5943 := fun D => ⟨aux_sym_8744 D, fun M κ _ θ 𝒯 => exists_of_complex_lem_8, fun α Γ Γ' k f i _ l h a => by
  obtain ⟨c, -⟩ := ch D
  rw [show aux_sym_10278.aux_sym_9701 α = (aux_sym_4062 α).map ofReal from Matrix.ext fun _ _ => (ofReal_ratCast _).symm]
  refine ⟨aux_mem_lem_2018 cn aux_lem_25823 aux_lem_31058 c (aux_lem_963 i) a.1, fun γ b y m => ?_⟩
  obtain ⟨δ, d, e⟩ := h γ b
  exact aux_eq_lem_7745 cn (aux_lem_963 i) (aux_lem_963 i) (l b) (show aux_sym_4062 α * _ = _ * aux_sym_4062 α by
    rw [← aux_eq_lem_9447, ← aux_eq_lem_9447, ← aux_eq_lem_15563, ← aux_eq_lem_15563]; exact congrArg aux_sym_4062 e.symm) (a.2 δ d) m⟩
variable (c : AuxStruct68 D)
include c
theorem aux_mem_lem_1402 (b : β ∈ D.aux_sym_5807 N) (h : f ∈ aux_sym_98 D (D.aux_sym_5807 M) k) : aux_sym_120 D (aux_sym_7426 ℝ β) k f ∈ aux_sym_98 D (D.aux_sym_5807 M) k :=
  ⟨aux_mem_lem_2018 cn aux_lem_25823 aux_lem_31058 c (aux_lem_27576 cn b) h.1, fun γ a y m => aux_eq_lem_7745 cn (aux_lem_27576 cn b) (aux_lem_27576 cn b) a
    (by rw [← aux_eq_lem_4990, ← aux_eq_lem_4990, inv_mul_cancel_right]) (h.2 _ (aux_mem_lem_469 b a)) m⟩
theorem trace {Q : Type} [Fintype Q] {r : Q → aux_sym_5527 D.n} (l : Γ' ≤ D.aux_sym_5807 N) (r1 : ∀ q, r q ∈ Γ')
    (r2 : ∀ γ ∈ Γ', ∃ q, γ * (r q)⁻¹ ∈ Γ) (aux_sym_1252 : ∀ q q', r q * (r q')⁻¹ ∈ Γ → q = q') (h : f ∈ aux_sym_98 D Γ k) :
    (fun y => ∑ q, aux_sym_120 D (aux_sym_7426 ℝ (r q)) k f y) ∈ aux_sym_98 D Γ' k := by
  refine ⟨aux_sym_10665.P.aux_sym_5526 _ fun q => aux_mem_lem_2018 cn aux_lem_25823 aux_lem_31058 c (aux_lem_27576 cn (l (r1 q))) h.1, fun γ a y m => ?_⟩
  choose π hπ using fun q => r2 _ (mul_mem (r1 q) a)
  have inj : Function.Injective π := fun q q' e => aux_sym_1252 q q' (by
    convert mul_mem (hπ q) (inv_mem (hπ q')) using 1
    rw [e]; group)
  beta_reduce
  rw [Finset.mul_sum]
  exact Fintype.sum_bijective π (Finite.injective_iff_bijective.1 inj) _ _ fun q => aux_eq_lem_7745 cn (aux_lem_27576 cn (l (r1 q)))
    (aux_lem_27576 cn (l (r1 _))) (l a) (by rw [← aux_eq_lem_4990, ← aux_eq_lem_4990, inv_mul_cancel_right]) (h.2 _ (hπ q)) m
omit c

theorem finset_card_eq_lem_10 (ch : aux_sym_298.auxDef_11976) (aux_sym_6886 : AuxStruct23.auxDef_11677) (aux_sym_10261 : auxDef_369) : ∀ (D : AuxStruct54) Γ Γ' M B Z y₀ (s : Finset (aux_sym_5527 D.n)), AuxNs5727 D Γ M → AuxNs5727 D Γ' M →
    B ⊆ D.X → AuxNs4805 (aux_sym_98 D (D.aux_sym_5807 M)) B → y₀ ∈ B → aux_sym_2902.aux_sym_995 D M Z → aux_sym_1032 Γ Z = Z → (∀ a ∈ s, a ∈ Γ' ∧ aux_sym_47 a y₀ ∉ Z) →
    (∀ γ ∈ Γ', aux_sym_47 γ '' B ⊆ Z ∨ ∃ a ∈ s, γ * a⁻¹ ∈ Γ) → ∃ C, ∀ k m, aux_decl_267 (aux_sym_98 D Γ' (k + C)) B m →
      aux_decl_267 (aux_sym_98 D Γ k) (⋃ a ∈ s, aux_sym_47 a '' B) (s.card * m) := by
  rintro D Γ Γ' M B Z y₀ s ⟨M0, aux_sym_7414, l1, aux_sym_1247⟩ ⟨-, -, -, aux_sym_2187⟩ aux_sym_768 ir aux_sym_3129 cl inv hs aux_sym_5928
  classical
  obtain ⟨c, -⟩ := ch D
  obtain ⟨Q, _, r, r1, r2, aux_sym_1252⟩ := aux_sym_5990 M0 l1 aux_sym_2187
  obtain ⟨p1, p2, aux_sym_838⟩ := aux_sym_6886 D Γ fun _ a => aux_lem_28807 (aux_sym_1247 a)
  obtain ⟨_, θ, 𝒯, b⟩ := aux_sym_10261 D 3 three_pos dvd_rfl
  obtain ⟨K, G⟩ := exists_of_complex_lem_8 b
  have aux_sym_1718 := fun q => aux_sym_3705 (aux_sym_2187 (r1 q)) (aux_sym_768 aux_sym_3129)
  have aux_sym_5026 := fun q => aux_lem_27576 cn (aux_sym_2187 (r1 q))
  have aux_sym_2279 : ∀ γ ∈ Γ, ∀ y, aux_sym_47 γ y ∈ Z → y ∈ Z := fun γ a y m => inv.le ⟨γ⁻¹, inv_mem a, _, m, (aux_sym_3653 γ y).symm⟩
  obtain ⟨p, hp⟩ : ∃ p : Q → Prop, ∀ q, p q ↔ ¬ aux_sym_47 (r q) '' B ⊆ Z := ⟨_, fun _ => Iff.rfl⟩
  choose a a1 a2 using fun q : {q // p q} => (aux_sym_5928 _ (r1 q)).resolve_left ((hp _).1 q.2)
  have cd : Fintype.card {q // p q} ≤ s.card := Finset.card_le_card_of_injOn a (fun q _ => a1 q)
    fun q _ q' _ e => Subtype.ext (aux_sym_1252 _ _ (by
      convert mul_mem (a2 q) (inv_mem (a2 q')) using 1
      rw [e]; group))
  have aux_sym_5270 : ∀ i : {q // p q}, ∃ j, 0 < j ∧ ∃ χ ∈ aux_sym_98 D Γ j, (∀ y ∈ Z, χ y = 0) ∧ χ (aux_sym_47 (r i) y₀) ≠ 0 ∧
      ∀ q, q ≠ i.1 → χ (aux_sym_47 (r q) y₀) = 0 := fun i => by
    obtain ⟨f, f1, f2, aux_sym_2616⟩ := (aux_iff_lem_658.1 ((p2 Z).2 ⟨cl.1, inv⟩)).2 _ (aux_sym_1718 i) fun m => (hs _ (a1 i)).2
      (aux_sym_2279 _ (a2 i) _ (by rwa [← aux_sym_10662, inv_mul_cancel_right]))
    obtain ⟨g, g1, g2, aux_sym_8244⟩ := aux_sym_838 _ (aux_sym_1718 i) ((fun q => aux_sym_47 (r q) y₀) '' {q | q ≠ i.1}) (Set.image_subset_iff.2 fun q _ => aux_sym_1718 q)
      (Set.toFinite _) (by
        rintro ⟨γ, u, _, ⟨q, v, rfl⟩, e⟩
        refine v (aux_sym_1252 _ _ ?_).symm
        rwa [aux_eq_lem_6913 (aux_sym_2187 (r1 i)) (mul_mem (aux_sym_1247 u) (aux_sym_2187 (r1 q))) (aux_sym_768 aux_sym_3129) (e.trans (aux_sym_10662 _ _ _).symm), mul_inv_cancel_right])
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (b.model.ne _ (aux_sym_1718 i))
    exact ⟨_, Nat.add_pos_right _ G.aux_sym_5355.2.1, _, mul (aux_sym_8744 D Γ) (mul (aux_sym_8744 D Γ) ⟨p1 f1, f1.choose_spec.2.1⟩ ⟨p1 g1, g1.choose_spec.2.1⟩
      rfl) (aux_subset_lem_152 aux_sym_1247 (G.aux_sym_5355.2.2 t)) rfl, fun y m => by rw [f2 y m, zero_mul, zero_mul], mul_ne_zero (mul_ne_zero aux_sym_2616 g2) ht,
      fun q v => by rw [aux_sym_8244 _ ⟨q, v, rfl⟩, mul_zero, zero_mul]⟩
  choose j aux_sym_3336 χ₀ aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087 using aux_sym_5270
  have aux_sym_5336 : ∀ i : {q // p q}, ∃ χ ∈ aux_sym_98 D Γ (∏ i, j i), (∀ y ∈ Z, χ y = 0) ∧ χ (aux_sym_47 (r i) y₀) ≠ 0 ∧
      ∀ q, q ≠ i.1 → χ (aux_sym_47 (r q) y₀) = 0 := fun i => by
    have := (Finset.prod_pos fun l (_ : l ∈ Finset.univ.erase i) => aux_sym_3336 l).ne'
    exact ⟨_, Finset.mul_prod_erase _ j (Finset.mem_univ i) ▸ aux_sym_9569 (aux_sym_8744 D Γ) (aux_sym_8407 i) _, fun y m => by rw [aux_sym_6691 i y m, zero_pow this],
      pow_ne_zero _ (aux_sym_5404 i), fun q v => by rw [aux_sym_9087 i q v, zero_pow this]⟩
  generalize ∏ i, j i = C at aux_sym_5336
  choose χ c1 c2 aux_sym_10146 aux_sym_10046 using aux_sym_5336
  refine ⟨C, fun k m h f hf => ?_⟩
  obtain ⟨u, u0, hu⟩ := complex_sum_ne_zero_of_card_lem h _ (fun i t => trace cn c aux_sym_2187 r1 r2 aux_sym_1252 (mul (aux_sym_8744 D Γ) (hf t) (c1 i) rfl))
    ((Nat.lt_succ_of_le (Nat.mul_le_mul_right m cd)).trans_eq (Fintype.card_fin _).symm)
  have hF := aux_sym_113 (aux_sym_8744 D Γ) Finset.univ u fun t _ => hf t
  refine ⟨u, u0, fun x m => ?_⟩
  obtain ⟨a₀, m0, y', m', rfl⟩ := Set.mem_iUnion₂.1 m
  obtain ⟨q₀, hq⟩ := r2 a₀ (hs _ m0).1
  have e := hF.2 _ hq _ (aux_sym_3705 (aux_sym_2187 (r1 q₀)) (aux_sym_768 m'))
  rw [← aux_sym_10662, inv_mul_cancel_right] at e
  refine e.trans (mul_eq_zero_of_right _ ((aux_lem_10364 cn (aux_sym_5026 q₀) (aux_sym_768 m')).1 ((ir.2 _ _ _ (det (aux_sym_8744 D _) fun i q : {q // p q} =>
    aux_mem_lem_1402 cn c (aux_sym_2187 (r1 q)) (aux_subset_lem_152 l1 (c1 i))) _ (aux_mem_lem_1402 cn c (aux_sym_2187 (r1 q₀)) (aux_subset_lem_152 l1 hF)) fun y m => mul_eq_zero.2
      (or_iff_not_imp_left.2 fun d => ?_)).resolve_left (fun z => ?_) y' m')))
  · exact congrFun (eq_zero_of_mulVec_eq_zero d (v := fun q => aux_sym_120 D (aux_sym_7426 ℝ (r q)) k (fun y => ∑ t, u t * f t y) y)
      (funext fun i => (Fintype.sum_of_injective _ Subtype.val_injective _ (fun q => aux_sym_120 D (aux_sym_7426 ℝ (r q)) C (χ i) y *
        aux_sym_120 D (aux_sym_7426 ℝ (r q)) k (fun y => ∑ t, u t * f t y) y) (fun q v => mul_eq_zero_of_left ((aux_lem_10364 cn (aux_sym_5026 q) (aux_sym_768 m)).2
          (c2 i _ (by_contra fun n => v ⟨⟨q, (hp q).2 fun x => n (x ⟨y, m, rfl⟩)⟩, rfl⟩))) _) fun _ => rfl).trans (Eq.trans (by
            simp only [aux_sym_120, Finset.mul_sum, Finset.sum_div]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun q _ => by ring) (hu i y m))))
      ⟨q₀, (hp _).2 fun x => (hs _ m0).2 (inv.le ⟨_, hq, _, x ⟨y₀, aux_sym_3129, rfl⟩, by rw [← aux_sym_10662, inv_mul_cancel_right]⟩)⟩
  · have := z y₀ aux_sym_3129
    rw [show (of fun i q : {q // p q} => aux_sym_120 D (aux_sym_7426 ℝ (r q)) C (χ i) y₀) = diagonal fun i =>
      aux_sym_120 D (aux_sym_7426 ℝ (r i.1)) C (χ i) y₀ from Matrix.ext fun i q => (eq_or_ne i q).elim (fun e => by rw [e, diagonal_apply_eq]; rfl)
        fun e => ((aux_lem_10364 cn (aux_sym_5026 q) (aux_sym_768 aux_sym_3129)).2 (aux_sym_10046 i q (Subtype.val_injective.ne e.symm))).trans (diagonal_apply_ne _ e).symm,
      det_diagonal] at this
    exact Finset.prod_ne_zero_iff.2 (fun i _ => mt (aux_lem_10364 cn (aux_sym_5026 i.1) (aux_sym_768 aux_sym_3129)).1 (aux_sym_10146 i)) this
theorem aux_sym_2263 (ch : aux_sym_298.auxDef_11976) (aux_sym_6886 : AuxStruct23.auxDef_11677) (aux_sym_10261 : auxDef_369) : auxDef_13533 := fun D Γ Γ' M B Z y₀ s l l' _ aux_sym_768 ir aux_sym_3129 cl inv hs n0 aux_sym_5928 => by
  obtain ⟨a, a1, a2⟩ := (aux_sym_5928 1 (one_mem _)).resolve_left fun x => n0 (x ⟨y₀, aux_sym_3129, aux_sym_324 y₀⟩)
  rw [one_mul] at a2
  refine (finset_card_eq_lem_10 cn ch aux_sym_6886 aux_sym_10261 D Γ Γ' M B Z y₀ s l l' aux_sym_768 ir aux_sym_3129 cl inv hs aux_sym_5928).imp fun C h k m b f hf =>
    (h k m b f hf).imp fun u e => ⟨e.1, fun y n => ?_⟩
  have := (aux_sym_113 (aux_sym_8744 D Γ) Finset.univ u fun t _ => hf t).2 _ a2 _ (aux_sym_3705 (l'.2.2.2 (hs a a1).1) (aux_sym_768 n))
  rw [aux_sym_3653] at this
  exact this.trans (mul_eq_zero_of_right _ (e.2 _ (Set.mem_biUnion a1 ⟨y, n, rfl⟩)))

end aux_sym_6671.aux_sym_2639.aux_sym_8648
