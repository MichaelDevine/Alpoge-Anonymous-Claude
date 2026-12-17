import Proofs.MvPolynomial.MvpolyPolySubmoduleNeZero6
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyInjective4

set_option autoImplicit false

noncomputable section
namespace aux_sym_6671.aux_sym_3000.aux_sym_3305
open Polynomial aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157

variable {T : aux_sym_6157}
structure aux_sym_7695 (m : T.aux_sym_6412) where
  H : Type
  [ring : CommRing H]
  [dom : IsDomain H]
  [alg : Algebra ℂ H]
  [aux_sym_2804 : IsIntegrallyClosed H]
  ev : T.X → H →ₐ[ℂ] ℂ
  inj : ∀ f g, (∀ x, ev x f = ev x g) → f = g
  aux_sym_8744 : ∀ f, ∃ (N : ℕ) (g : ℕ → H), (∀ j, aux_sym_10576 j (ev · (g j))) ∧ f = ∑ j ∈ Finset.range N, g j
  inc : ∀ f, ∃ F, ∀ x, ev x F = T.ev x f
  aux_sym_8472 : ∀ (g : T.G) f, ∃ F, ∀ x, ev x F = ev (g⁻¹ • x) f
  full : ∀ j f, aux_sym_10576 j (ev · f) → (∀ g ∈ m.Γ, ∀ x, ev (g • x) f = ev x f) →
    ∃ (l : ℕ) (c : Fin l → ℂ) (b : Fin l → T.R), ∀ x, ev x f = ∑ i, c i * T.ev x (b i)
  aux_sym_6886 : ∀ A ≤ m.Γ, ∀ x, ∀ g ∈ m.Γ, g ∉ A → ∃ f, (∀ a ∈ A, ∀ y, ev (a • y) f = ev y f) ∧ ev (g • x) f ≠ ev x f
attribute [instance] aux_sym_7695.ring aux_sym_7695.dom aux_sym_7695.alg aux_sym_7695.aux_sym_2804
namespace aux_sym_7695
variable {m : T.aux_sym_6412} (h : aux_sym_7695 m)

theorem ring_hom_eq_lem_83 : ∃ i : T.R →+* h.H, ∀ f x, h.ev x (i f) = T.ev x f := by
  choose i e using h.inc
  exact ⟨⟨⟨⟨i, h.inj _ _ (by simp [e])⟩, fun a b => h.inj _ _ (by simp [e])⟩, h.inj _ _ (by simp [e]),
    fun a b => h.inj _ _ (by simp [e])⟩, e⟩

theorem aux_eq_lem_4808 : ∃ _ : MulSemiringAction T.G h.H, ∀ (g : T.G) f x, h.ev x (g • f) = h.ev (g⁻¹ • x) f := by
  choose i e using h.aux_sym_8472
  let _ : SMul T.G h.H := ⟨i⟩
  replace e : ∀ (g : T.G) f x, h.ev x (g • f) = h.ev (g⁻¹ • x) f := e
  exact ⟨{ one_smul f := h.inj _ _ (by simp [e]), mul_smul a b f := h.inj _ _ (by simp [e, mul_smul])
           smul_zero g := h.inj _ _ (by simp [e]), smul_add g a b := h.inj _ _ (by simp [e])
           smul_one g := h.inj _ _ (by simp [e]), smul_mul g a b := h.inj _ _ (by simp [e]) }, e⟩

instance : Algebra T.R h.H := h.ring_hom_eq_lem_83.choose.toAlgebra
instance : MulSemiringAction T.G h.H := h.aux_eq_lem_4808.choose

theorem alg_hom_eq_lem_261 (f : T.R) (x : T.X) : h.ev x (algebraMap T.R h.H f) = T.ev x f :=
  h.ring_hom_eq_lem_83.choose_spec f x

theorem aux_sym_4673 (g : T.G) (f : h.H) (x : T.X) : h.ev x (g • f) = h.ev (g⁻¹ • x) f :=
  h.aux_eq_lem_4808.choose_spec g f x

instance : IsScalarTower aux_sym_4014 T.R h.H := .of_algebraMap_eq fun c => h.inj _ _ fun x =>
  ((h.ev x).commutes c.1).trans (((T.ev x).commutes c).symm.trans (h.alg_hom_eq_lem_261 _ x).symm)
instance : SMulCommClass T.G ℂ h.H := ⟨fun g c f => h.inj _ _ fun x => by simp [aux_sym_4673]⟩
instance : FaithfulSMul T.R h.H := (faithfulSMul_iff_algebraMap_injective ..).2 fun a b e => aux_eq_lem_11073 fun x => by
  rw [← h.alg_hom_eq_lem_261, e, h.alg_hom_eq_lem_261]

theorem alg_hom_eq_lem_172 (g : T.G) (f : T.R) : g • algebraMap T.R h.H f = algebraMap T.R h.H (T.ρ g f) :=
  h.inj _ _ fun x => by rw [aux_sym_4673, alg_hom_eq_lem_261, alg_hom_eq_lem_261, aux_eq_lem_303]

theorem aux_eq_lem_1258 {P Q : h.H[X]} (e : ∀ x (s : ℂˣ), P.eval₂ (h.ev x : h.H →+* ℂ) s.1 = Q.eval₂ (h.ev x : h.H →+* ℂ) s.1) : P = Q :=
  Polynomial.ext fun n => h.inj _ _ fun x => by
    have := eq_of_infinite_eval_eq (P.map (h.ev x : h.H →+* ℂ)) (Q.map _) ((Set.finite_singleton 0).infinite_compl.mono
      fun s (z : s ≠ 0) => (eval_map _ _).trans ((e x (.mk0 s z)).trans (eval_map _ _).symm))
    simpa using congrArg (coeff · n) this

theorem aux_sym_9676 : ∃ γ : h.H →+* h.H[X], (∀ j f, aux_sym_10576 j (h.ev · f) → γ f = monomial j f) ∧ (∀ f, γ (algebraMap T.R _ f) =
    (T.aux_sym_9676 f).map (algebraMap T.R _)) ∧ ∀ f, (∀ g : T.G, γ (g • f) = g • γ f) ∧ (∀ j, aux_sym_10576 j (h.ev · ((γ f).coeff j))) ∧
      f = ∑ j ∈ Finset.range ((γ f).natDegree + 1), (γ f).coeff j := by
  have : ∀ f, ∃ P : h.H[X], (∀ x (s : ℂˣ), P.eval₂ (h.ev x : h.H →+* ℂ) s.1 = h.ev (s • x) f) ∧ ∀ j, aux_sym_10576 j (h.ev · (P.coeff j)) :=
    fun f => by
      obtain ⟨N, g, a, rfl⟩ := h.aux_sym_8744 f
      refine ⟨∑ j ∈ Finset.range N, monomial j (g j), fun x s => ?_, fun j => ?_⟩
      · simp only [eval₂_finset_sum, eval₂_monomial, map_sum, fun j => a j s x, mul_comm]; rfl
      · simp only [finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq']
        split_ifs
        exacts [a j, fun _ _ => by simp]
  choose γ e d using this
  refine ⟨⟨⟨⟨γ, h.aux_eq_lem_1258 fun x s => by simp [e]⟩, fun a b => h.aux_eq_lem_1258 fun x s => by simp [e]⟩, h.aux_eq_lem_1258 fun x s => by simp [e],
    fun a b => h.aux_eq_lem_1258 fun x s => by simp [e]⟩, fun j f k => h.aux_eq_lem_1258 fun x s => (e f x s).trans ?_,
    fun f => h.aux_eq_lem_1258 fun x s => (e _ x s).trans ?_, fun f => ⟨fun g => h.aux_eq_lem_1258 fun x s => (e _ x s).trans ?_, d f, h.inj _ _ fun x => ?_⟩⟩
  · rw [eval₂_monomial, mul_comm]; exact k s x
  · rw [alg_hom_eq_lem_261, eval₂_map, ← ring_hom_complex_eq_lem_5, show (h.ev x : h.H →+* ℂ).comp (algebraMap T.R h.H) = T.ev x from RingHom.ext (h.alg_hom_eq_lem_261 · x)]
  · rw [aux_sym_4673, T.aux_sym_1126, ← e, smul_eq_map, eval₂_map, show (h.ev x : h.H →+* ℂ).comp (MulSemiringAction.toRingHom T.G h.H g) =
      h.ev (g⁻¹ • x) from RingHom.ext (h.aux_sym_4673 g · x)]
    rfl
  · simpa [eval₂_eq_sum_range] using (e f x 1).symm

theorem submodule_alg_hom_mem_lem_2 {f : h.H} (k : ∀ g : m.Γ, g • f = f) : f ∈ Submodule.span ℂ (Set.range (algebraMap T.R h.H)) := by
  obtain ⟨γ, -, -, e⟩ := h.aux_sym_9676
  rw [(e f).2.2]
  refine sum_mem fun j _ => ?_
  obtain ⟨l, c, b, q⟩ := h.full j _ ((e f).2.1 j) fun g a x => by
    rw [← inv_inv g, ← aux_sym_4673, ← coeff_smul, ← (e f).1, show g⁻¹ • f = f from k ⟨_, inv_mem a⟩]
  rw [h.inj ((γ f).coeff j) (∑ i, c i • algebraMap T.R h.H (b i)) fun x => by simp [q, alg_hom_eq_lem_261]]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

abbrev aux_sym_8586 := integralClosure T.R h.H
instance : MulSemiringAction T.G h.aux_sym_8586 where
  smul g f := ⟨g • f.1, IsIntegral.map_of_comp_eq (T.ρ g : T.R →+* T.R) (MulSemiringAction.toRingHom T.G h.H g)
    (RingHom.ext fun a => (h.alg_hom_eq_lem_172 g a).symm) f.2⟩
  one_smul f := Subtype.ext (one_smul T.G f.1)
  mul_smul a b f := Subtype.ext (mul_smul a b f.1)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g a b := Subtype.ext (smul_add g a.1 b.1)
  smul_one g := Subtype.ext (smul_one g)
  smul_mul g a b := Subtype.ext (smul_mul' g a.1 b.1)
instance : SMulCommClass T.G aux_sym_4014 h.aux_sym_8586 := ⟨fun g c f => Subtype.ext (smul_comm g c.1 f.1)⟩
instance : IsIntegrallyClosed h.aux_sym_8586 := .of_isIntegrallyClosed_of_isIntegrallyClosedIn _ h.H
def aux_decl_404 : h.aux_sym_8586 →ₐ[aux_sym_4014] h.H := h.aux_sym_8586.val.restrictScalars aux_sym_4014
def aux_sym_10826 (x : T.X) : h.aux_sym_8586 →ₐ[aux_sym_4014] ℂ := ((h.ev x).restrictScalars aux_sym_4014).comp h.aux_decl_404

theorem aux_sym_3998 (f : h.aux_sym_8586) : IsIntegral (m.A ⊤ ⊤) f.1 :=
  have : Algebra.IsIntegral (m.A ⊤ ⊤) T.R := ⟨m.aux_lem_5776⟩
  isIntegral_trans _ f.2

theorem aux_sym_1032 (f : h.aux_sym_8586) : (MulAction.orbit m.Γ f.1).Finite := by
  obtain ⟨P, p1, p2⟩ := h.aux_sym_3998 f
  refine (P.rootSet_finite h.H).subset fun _ ⟨g, e⟩ => e ▸ p1.mem_rootSet.2 ?_
  have := hom_eval₂ P (algebraMap _ _) (MulSemiringAction.toRingHom T.G h.H g.1) f.1
  rw [p2, map_zero, show RingHom.comp _ _ = algebraMap (m.A ⊤ ⊤) h.H from RingHom.ext fun a =>
    (h.alg_hom_eq_lem_172 g.1 a.1).trans (congrArg _ (m.aux_mem_lem_2490 a.2 _ g.2))] at this
  exact this.symm

theorem aux_sym_4985 (T : aux_sym_6157) : Nonempty T.X :=
  by_contra fun n => T.aux_sym_5277.1 (aux_lem_25856 fun x => (n ⟨x⟩).elim)

theorem den {f : h.aux_sym_8586} (k : ∀ x, m.AuxNs243 aux_sym_4014 x → h.aux_sym_10826 x f = 0) : f = 0 := by_contra fun n => by
  obtain ⟨a, a0, b, e⟩ := (h.aux_sym_3998 f).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero fun z => n (Subtype.ext z))
  obtain ⟨P, p⟩ := (Algebra.adjoin_range_eq_range_aeval aux_sym_4014 m.z).le ((m.full _).1 (m.aux_mem_lem_2490 a.2))
  obtain ⟨x₀⟩ := aux_sym_4985 T
  obtain ⟨c, hc, u⟩ := ((m.aux_sym_8060 _).1 ⟨x₀, rfl⟩).1
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := aux_sym_2431 m.z (P := P * ∏ i ∈ c.support, .X i) (by
    rw [map_mul, map_prod]
    exact mul_ne_zero (fun z => a0 (Subtype.ext (p.symm.trans z))) (Finset.prod_ne_zero_iff.2 fun i hi z => u i hi (by
      rw [MvPolynomial.aeval_X] at z; simp [z])))
  have aux_sym_741 : ∀ Q : MvPolynomial m.κ aux_sym_4014, MvPolynomial.aeval (fun i => (w i : ℂ)) Q = algebraMap aux_sym_4014 ℂ (MvPolynomial.aeval w Q) :=
    MvPolynomial.aeval_algebraMap_apply ℂ w
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at aux_sym_3055
  obtain ⟨x, hx⟩ := (m.aux_sym_8060 fun i => (w i : ℂ)).2 ⟨⟨c, hc, fun i hi => by simpa using aux_sym_3055.2 i hi⟩, fun Q q => by rw [aux_sym_741, aux_sym_2416 Q q, map_zero]⟩
  have z : h.ev x f.1 = 0 := k x fun i => congrFun hx i ▸ (w i).2
  refine aux_sym_3055.1 ((map_eq_zero (algebraMap aux_sym_4014 ℂ)).1 ?_)
  rw [← aux_sym_741, hx, ← MvPolynomial.comp_aeval_apply, show MvPolynomial.aeval m.z P = a.1 from p, ← h.alg_hom_eq_lem_261,
    show algebraMap T.R h.H a.1 = _ from e, map_mul, z, zero_mul]

theorem aux_decl_142 (ι : Type) (s : Finset ι) (c : ι → ℂ) (y : ι → h.aux_sym_8586) (e : ∑ i ∈ s, c i • h.aux_decl_404 (y i) = 0) (Λ : ℂ →ₗ[aux_sym_4014] aux_sym_4014) :
    ∑ i ∈ s, Λ (c i) • y i = 0 := h.den fun x k => by
  have l : m.A ⊤ ⊤ ≤ aux_sym_4014.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ) :=
    m.aux_sym_4136 (fun c _ => ((T.ev x).commutes c).symm.subst (motive := (· ∈ aux_sym_4014)) c.2) k
  have v : ∀ f, ∃ a : aux_sym_4014, h.aux_sym_10826 x f = a := fun f => ⟨⟨_, mem_algebraicClosure_iff.2 ((IsIntegral.map_of_comp_eq (T := aux_sym_4014)
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict aux_sym_4014 fun a => l a.2) (h.ev x : h.H →+* ℂ)
    (RingHom.ext fun a => (h.alg_hom_eq_lem_261 a.1 x).symm) (h.aux_sym_3998 f)).isAlgebraic.restrictScalars ℚ)⟩, rfl⟩
  choose v aux_sym_6589 using v
  have z : ∑ i ∈ s, v (y i) • c i = 0 := by
    have := congrArg (h.ev x) e
    rw [map_sum, map_zero] at this
    exact (Finset.sum_congr rfl fun i _ => by rw [map_smul, show h.ev x (h.aux_decl_404 _) = _ from aux_sym_6589 _]; exact mul_comm _ _).trans this
  rw [map_sum, ← show algebraMap aux_sym_4014 ℂ (Λ (∑ i ∈ s, v (y i) • c i)) = 0 by rw [z, map_zero, map_zero], map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, aux_sym_6589, smul_eq_mul, map_mul, mul_comm]; rfl

theorem aux_sym_3414 {f : h.aux_sym_8586} (k : ∀ g : m.Γ, g • f = f) : f ∈ Set.range (algebraMap T.R h.aux_sym_8586) := by
  obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (h.submodule_alg_hom_mem_lem_2 (f := f.1) fun g => congrArg Subtype.val (k g))
  obtain ⟨Λ, l⟩ := (Algebra.linearMap aux_sym_4014 ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have := h.aux_decl_142 _ c.support.insertNone (·.elim 1 c) (·.elim (-f) (algebraMap T.R h.aux_sym_8586)) (by
    rw [Finset.sum_insertNone]; exact (congrArg₂ (· + ·) (one_smul _ _) e).trans (neg_add_cancel _)) Λ
  rw [Finset.sum_insertNone, Option.elim_none, show Λ 1 = 1 from LinearMap.congr_fun l 1, one_smul, Option.elim_none,
    neg_add_eq_zero] at this
  exact ⟨∑ a ∈ c.support, Λ (c a) • a, ((map_sum (IsScalarTower.toAlgHom aux_sym_4014 T.R h.aux_sym_8586) _ _).trans
    (Finset.sum_congr rfl fun a _ => map_smul _ _ _)).trans this.symm⟩

def AuxNs231 : Set (Subgroup T.G) := {A | ∃ B ∈ T.Op, ∃ E : Finset h.aux_sym_8586, B ⊓ ⨅ f : E, MulAction.stabilizer T.G f.1 ≤ A}
variable {A : Subgroup T.G}

theorem aux_sym_204 (o : A ∈ h.AuxNs231) : A.relIndex m.Γ ≠ 0 := fun z => by
  obtain ⟨B, b, E, l⟩ := o
  refine Subgroup.relIndex_inf_ne_zero (m.op.2 B b) (Subgroup.relIndex_iInf_ne_zero fun f : E => ?_)
    (Subgroup.relIndex_eq_zero_of_le_left l z)
  rw [Subgroup.relIndex, show (MulAction.stabilizer T.G f.1).subgroupOf m.Γ = MulAction.stabilizer m.Γ f.1.1 from
    Subgroup.ext fun g => Subtype.ext_iff (a1 := g.1 • f.1) (a2 := f.1), MulAction.index_stabilizer]
  exact Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self _) (h.aux_sym_1032 _)

theorem gen (o : A ∈ h.AuxNs231) {W : Type} [AddCommGroup W] [Module aux_sym_4014 W] (e : h.aux_sym_8586 →ₗ[aux_sym_4014] W) (k : ∀ g ∈ m.Γ, g ∉ A →
    ∃ v, (∀ a ∈ A ⊓ m.Γ, a • v = v) ∧ e (g • v) ≠ e v) : ∃ v : h.aux_sym_8586, (∀ g : m.Γ, g.1 ∈ A → g • v = v) ∧
      ∀ g : m.Γ, e (g • v) = e v → g.1 ∈ A :=
  have : (A.subgroupOf m.Γ).FiniteIndex := ⟨h.aux_sym_204 o⟩
  eq_of_linear_map_subgroup_lem ((DistribMulAction.toModuleEnd aux_sym_4014 h.aux_sym_8586).comp m.Γ.subtype) (A.subgroupOf m.Γ) e fun g n =>
    (k g g.2 n).imp fun _ t => ⟨fun a b => t.1 a ⟨b, a.2⟩, t.2⟩

theorem aux_sym_168 (o : A ∈ h.AuxNs231) : ∃ v : h.aux_sym_8586, ∀ g : m.Γ, g • v = v → g.1 ∈ A := by
  obtain ⟨B, b, E, l⟩ := o
  refine (h.gen ⟨B, b, E, le_rfl⟩ .id fun g a n => by_contra fun k => n ?_).imp fun v t g e => l (t.2 g e)
  push Not at k
  obtain ⟨x⟩ := aux_sym_4985 T
  refine Subgroup.mem_inf.2 ⟨B.inv_mem_iff.1 (m.aux_sym_10556 ((T.up B b).2.1 _ m.op.1) inf_le_right (inv_mem a) (x := x) fun f q => ?_).1,
    Subgroup.mem_iInf.2 fun f => k _ fun a t => Subgroup.mem_iInf.1 t.1.2 f⟩
  rw [← h.alg_hom_eq_lem_261, ← h.alg_hom_eq_lem_261, ← aux_sym_4673]
  exact congrArg (h.aux_sym_10826 x) (k (algebraMap T.R h.aux_sym_8586 f) fun a t => Subtype.ext ((h.alg_hom_eq_lem_172 a f).trans (congrArg _ (q a ⟨t.1.1, t.2⟩))))

theorem complex_finset_eq_lem_3 (o : A ∈ h.AuxNs231) {f : h.H} (k : ∀ a ∈ A, a • f = f) : ∃ (ι : Type) (s : Finset ι) (c : ι → ℂ) (y : ι → h.aux_sym_8586),
    f = ∑ i ∈ s, c i • h.aux_decl_404 (y i) := by
  obtain ⟨θ, t⟩ := h.aux_sym_168 o
  obtain ⟨P, -, -, -, p1, p2, aux_sym_838⟩ := aux_sym_9907 (h.aux_sym_1032 θ)
  obtain ⟨Q, aux_sym_1323, aux_sym_1492, -⟩ := aux_sym_838 f fun g e => k _ (t g (Subtype.ext e))
  have fin : (MulAction.orbit m.Γ f).Finite := Set.finite_of_ncard_ne_zero (by
    rw [← MulAction.index_stabilizer]
    exact fun z => h.aux_sym_204 o (Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_dvd_of_le fun g a => k _ a)))
  obtain ⟨M, m1, aux_sym_1112, aux_sym_9946, -⟩ := aux_sym_9907 fin
  have sp : ∀ (N : h.H[X]), (∀ g : m.Γ, g • N = N) → ∀ i (b : h.aux_sym_8586), N.coeff i * b.1 ∈ Submodule.span ℂ (Set.range h.aux_decl_404) :=
    fun N n i b => (Submodule.span_le (p := (Submodule.span ℂ (Set.range h.aux_decl_404)).comap (LinearMap.mulRight ℂ b.1))).2
      (by rintro _ ⟨a, rfl⟩; exact Submodule.subset_span ⟨algebraMap T.R h.aux_sym_8586 a * b, rfl⟩)
      (h.submodule_alg_hom_mem_lem_2 fun g => congrArg (coeff · i) (n g))
  obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (spec h.aux_decl_404 h.aux_decl_142
    (D := ⟨_, (p2 h.aux_sym_8586.toSubring fun g => (g • θ).2).1⟩) (p1 _ (RingHom.id _) fun _ => id)
    (((mul_comm _ _).trans aux_sym_1492.symm).symm.subst (motive := (· ∈ Submodule.span ℂ (Set.range h.aux_decl_404))) (by
      rw [eval_eq_sum_range]; exact sum_mem fun i _ => sp Q aux_sym_1323 i (θ ^ i))) m1 (fun i => mul_one (M.coeff i) ▸ sp M aux_sym_1112 i 1) aux_sym_9946)
  exact ⟨_, _, _, id, e.symm⟩

theorem submodule_linear_map_eq_lem_3 (o : A ∈ h.AuxNs231) {f : h.H} (k : ∀ a ∈ A, a • f = f) : f ∈ Submodule.span ℂ (h.aux_decl_404 '' {y | ∀ (L : h.H →ₗ[ℂ] h.H)
    (L' : h.aux_sym_8586 →ₗ[aux_sym_4014] h.aux_sym_8586), (∀ b, h.aux_decl_404 (L' b) = L (h.aux_decl_404 b)) → L f = f → L' y = y}) := by
  obtain ⟨ι, s, c, y, e⟩ := h.complex_finset_eq_lem_3 o k
  refine Submodule.span_mono ?_ (e.symm.subst (motive := (· ∈ Submodule.span ℂ _)) (AuxNs6506.aux_sym_3244 (k := aux_sym_4014) s c fun i => h.aux_decl_404 (y i)))
  rintro _ ⟨Λ, rfl⟩
  refine ⟨∑ i ∈ s, Λ (c i) • y i, fun L L' l q => ?_, by simp only [map_sum, map_smul, algebraMap_smul]⟩
  have := h.aux_decl_142 ι s c (fun i => L' (y i) - y i) (by
    simp only [map_sub, smul_sub, Finset.sum_sub_distrib, l, ← map_smul L, ← map_sum L, ← e, q, sub_self]) Λ
  simpa only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero, map_sum, map_smul] using this

theorem aux_decl_321 (o : A ∈ h.AuxNs231) (l : A ≤ m.Γ) {g : T.G} (a : g ∈ m.Γ) (x : T.X)
    (k : ∀ v : h.aux_sym_8586, (∀ a ∈ A, a • v = v) → h.aux_sym_10826 (g • x) v = h.aux_sym_10826 x v) : g ∈ A := by_contra fun n => by
  obtain ⟨f, f1, f2⟩ := h.aux_sym_6886 A l x g a n
  have q : ∀ a ∈ A, a • f = f := fun a b => h.inj _ _ fun y => (h.aux_sym_4673 ..).trans (f1 _ (inv_mem b) y)
  refine f2 ((Submodule.span_le (p := LinearMap.eqLocus (h.ev (g • x)).toLinearMap (h.ev x).toLinearMap)).2 ?_ (h.submodule_linear_map_eq_lem_3 o q))
  rintro _ ⟨y, t, rfl⟩
  exact k y fun a b => t (DistribMulAction.toModuleEnd ℂ h.H a) (DistribMulAction.toModuleEnd aux_sym_4014 h.aux_sym_8586 a) (fun _ => rfl) (q a b)

theorem aux_decl_367 (x : T.X) (a b : h.aux_sym_8586) : ∃ θ : h.aux_sym_8586, (∃ P : T.R[X], aeval θ P = 0 ∧ (h.aux_sym_10826 x : h.aux_sym_8586 →+* ℂ) (aeval θ P.derivative) ≠ 0) ∧
    a ∈ aux_sym_9554 (R := T.R) (h.aux_sym_10826 x : h.aux_sym_8586 →+* ℂ) θ ∧ b ∈ aux_sym_9554 (R := T.R) (h.aux_sym_10826 x : h.aux_sym_8586 →+* ℂ) θ := by
  classical
  have o : _ ∈ h.AuxNs231 := ⟨m.Γ, m.op.1, {a, b}, le_rfl⟩
  obtain ⟨θ, t1, t2⟩ := h.gen o (h.aux_sym_10826 x).toLinearMap fun g c n => by_contra fun k => n (inv_mem_iff.1
    (h.aux_decl_321 o inf_le_left (inv_mem c) x fun v q => (h.aux_sym_4673 g v.1 x).symm.trans (by_contra fun z => k ⟨v, fun a t => q a t.1, z⟩)))
  obtain ⟨P, -, p1, p2, aux_sym_838, -, aux_sym_2364⟩ := aux_sym_9907 (G := m.Γ) (θ := θ) (((h.aux_sym_1032 θ).preimage Subtype.val_injective.injOn).subset
    fun _ ⟨g, e⟩ => ⟨g, congrArg Subtype.val e⟩)
  have aux_sym_4565 : ∀ N : h.aux_sym_8586[X], (∀ g : m.Γ, g • N = N) → ∃ N₀ : T.R[X], N₀.map (algebraMap _ _) = N := fun N n =>
    (lifts_iff_coeff_lifts _).2 fun i => h.aux_sym_3414 fun g => congrArg (coeff · i) (n g)
  obtain ⟨P, rfl⟩ := aux_sym_4565 P p1
  simp only [derivative_map, eval_map_algebraMap] at p2 aux_sym_838 aux_sym_2364
  have u := aux_sym_838 ℂ (h.aux_sym_10826 x : h.aux_sym_8586 →+* ℂ) fun g e => t1 g (t2 g e)
  have k : ∀ f ∈ ({a, b} : Finset h.aux_sym_8586), f ∈ aux_sym_9554 (R := T.R) (h.aux_sym_10826 x : h.aux_sym_8586 →+* ℂ) θ := fun f c => by
    obtain ⟨Q, aux_sym_1323, aux_sym_1492, -⟩ := aux_sym_2364 f fun g e => Subgroup.mem_iInf.1 (t2 g (congrArg _ e)).2 ⟨f, c⟩
    obtain ⟨Q, rfl⟩ := aux_sym_4565 Q aux_sym_1323
    exact ⟨_, Q, u, aux_sym_1492.symm.trans (eval_map_algebraMap _ _)⟩
  exact ⟨θ, ⟨P, p2, u⟩, k a (by simp), k b (by simp)⟩

end aux_sym_7695
end aux_sym_6671.aux_sym_3000.aux_sym_3305
