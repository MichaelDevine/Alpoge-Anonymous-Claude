import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly136
import Proofs.Valuation.ValuationDerivationKaehlerEq5
import Proofs.Polynomial.PolyLinearMapIdealEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4702.aux_sym_6157
open Polynomial aux_sym_6671.AuxNs462.T
variable {T : aux_sym_6157} {f : T.R} {g : T.G} {j : ℕ} {A : Subgroup T.G}

instance : CharZero T.R := charZero_of_injective_algebraMap (algebraMap aux_sym_4014 T.R).injective
theorem aux_injective_lem_259 : Function.Injective T.ι := IsFractionRing.injective _ _
instance : CharZero T.Ω := charZero_of_injective_algebraMap (R := T.R) aux_injective_lem_259
instance : IsAlgClosed aux_sym_4014 := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
theorem alg_hom_complex_nonempty_lem_2 (L : Type) [Field L] [Algebra aux_sym_4014 L] [Algebra.IsIntegral aux_sym_4014 L] : Nonempty (L →ₐ[aux_sym_4014] ℂ) := ⟨IsAlgClosed.lift⟩
theorem aux_lem_25856 (h : ∀ x, T.ev x f = 0) : f = 0 := by_contra fun n =>
  (T.ind {f} (LinearIndepOn.singleton n)).ne_zero rfl (funext h)
theorem aux_eq_lem_11073 {f' : T.R} (h : ∀ x, T.ev x f = T.ev x f') : f = f' := sub_eq_zero.1 (aux_lem_25856 fun x => by rw [map_sub, h, sub_self])
theorem aux_eq_lem_303 (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g f) = T.ev (g⁻¹ • x) f := by rw [← T.aux_sym_2867 g f (g⁻¹ • x), smul_inv_smul]
theorem aux_eq_lem_12397 (g g' : T.G) (f : T.R) : T.ρ (g * g') f = T.ρ g (T.ρ g' f) := by rw [map_mul]; rfl
theorem aux_eq_lem_28 (g : T.G) (f : T.R) : T.ρ g (T.ρ g⁻¹ f) = f := by rw [← aux_eq_lem_12397, mul_inv_cancel, map_one]; rfl
theorem aux_eq_lem_9955 (Φ : T.R ≃+* T.R) (f : T.R) : T.ext Φ (T.ι f) = T.ι (Φ f) := IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
theorem aux_lem_8148 (h : T.aux_sym_235 j f) : T.aux_sym_235 j (T.ρ g f) := fun s x => by simp only [aux_eq_lem_303, T.aux_sym_1126]; exact h s _
theorem aux_lem_10103 {f' : T.R} {j' : ℕ} (h : T.aux_sym_235 j f) (h' : T.aux_sym_235 j' f') : T.aux_sym_235 (j + j') (f * f') := fun s x => by
  simp only [map_mul, h s x, h' s x]; ring
theorem aux_lem_17953 (h : T.aux_sym_235 j f) (n : ℕ) : T.aux_sym_235 (j * n) (f ^ n) := fun s x => by simp only [map_pow, h s x]; ring
theorem alg_hom_lem_50 (c : aux_sym_4014) : T.aux_sym_235 0 (algebraMap aux_sym_4014 T.R c) := fun s x => by simp
theorem aux_eq_lem_1258 {P Q : T.R[X]} (h : ∀ x (s : ℂˣ), P.eval₂ (T.ev x : T.R →+* ℂ) s.1 = Q.eval₂ (T.ev x : T.R →+* ℂ) s.1) : P = Q :=
  Polynomial.ext fun n => aux_eq_lem_11073 fun x => by
    have := eq_of_infinite_eval_eq (P.map (T.ev x : T.R →+* ℂ)) (Q.map _) ((Set.finite_singleton 0).infinite_compl.mono
      fun s (z : s ≠ 0) => (eval_map _ _).trans ((h x (.mk0 s z)).trans (eval_map _ _).symm))
    simpa using congrArg (coeff · n) this
theorem poly_ring_hom_eq_lem (T : aux_sym_6157) : ∃ γ : T.R →ₐ[aux_sym_4014] T.R[X], ∀ f x (s : ℂˣ), (γ f).eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f := by
  have : ∀ f, ∃ P : T.R[X], ∀ x (s : ℂˣ), P.eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f := fun f => by
    obtain ⟨N, g, a, rfl⟩ := T.aux_sym_8744 f
    exact ⟨∑ j ∈ Finset.range N, monomial j (g j), fun x s => by
      simp only [eval₂_finset_sum, eval₂_monomial, map_sum, fun j => a j s x, mul_comm]; rfl⟩
  choose γ e using this
  exact ⟨⟨⟨⟨⟨γ, aux_eq_lem_1258 fun x s => by simp [e]⟩, fun a b => aux_eq_lem_1258 fun x s => by simp [e]⟩, aux_eq_lem_1258 fun x s => by simp [e],
    fun a b => aux_eq_lem_1258 fun x s => by simp [e]⟩, fun c => aux_eq_lem_1258 fun x s => by simp [e]⟩, e⟩
def aux_sym_9676 (T : aux_sym_6157) : T.R →ₐ[aux_sym_4014] T.R[X] := (poly_ring_hom_eq_lem T).choose
theorem ring_hom_complex_eq_lem_5 (f : T.R) (x : T.X) (s : ℂˣ) : (T.aux_sym_9676 f).eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f := (poly_ring_hom_eq_lem T).choose_spec f x s
theorem aux_eq_lem_15515 (h : T.aux_sym_235 j f) : T.aux_sym_9676 f = monomial j f := aux_eq_lem_1258 fun x s => by
  rw [ring_hom_complex_eq_lem_5, eval₂_monomial, mul_comm]; exact h s x
theorem eval_eq_lem_118 (f : T.R) : (T.aux_sym_9676 f).eval 1 = f := aux_eq_lem_11073 fun x => by
  simpa using (eval₂_at_one (T.ev x : T.R →+* ℂ)).symm.trans (ring_hom_complex_eq_lem_5 f x 1)
theorem eq_of_ring_hom_lem_221 (Φ : T.R →+* T.R) (h : ∀ j f, T.aux_sym_235 j f → T.aux_sym_235 j (Φ f)) (f : T.R) : T.aux_sym_9676 (Φ f) = (T.aux_sym_9676 f).map Φ := by
  obtain ⟨N, g, a, rfl⟩ := T.aux_sym_8744 f
  simp only [map_sum, Polynomial.map_sum, fun j => aux_eq_lem_15515 (a j), fun j => aux_eq_lem_15515 (h j _ (a j)), map_monomial]
theorem coeff_lem_24 (f : T.R) (j : ℕ) : T.aux_sym_235 j ((T.aux_sym_9676 f).coeff j) := by
  obtain ⟨N, g, a, rfl⟩ := T.aux_sym_8744 f
  simp only [map_sum, fun j => aux_eq_lem_15515 (a j), finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs
  exacts [a j, fun s x => by simp]
theorem coeff_mem_lem_58 (h : f ∈ T.aux_sym_35 A) (j : ℕ) : (T.aux_sym_9676 f).coeff j ∈ T.aux_sym_35 A := fun g m =>
  (coeff_map (T.ρ g : T.R →+* T.R) j).symm.trans (by rw [← eq_of_ring_hom_lem_221 _ fun _ _ => aux_lem_8148]; exact congrArg (fun a => (T.aux_sym_9676 a).coeff j) (h g m))
def aux_sym_4831 (A : Subgroup T.G) : Subalgebra aux_sym_4014 T.R where
  carrier := T.aux_sym_35 A
  mul_mem' a b g m := by rw [map_mul, a g m, b g m]
  add_mem' a b g m := by rw [map_add, a g m, b g m]
  algebraMap_mem' c g _ := (T.ρ g).commutes c

namespace aux_sym_6412
variable (m : T.aux_sym_6412) (V : ValuationSubring ℂ) {K : IntermediateField ℚ ℂ}
theorem aux_sym_961 (i : m.κ) : m.z i ∈ T.aux_sym_35 m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
theorem aux_mem_lem_1810 (i : m.κ) : m.z i ∈ m.A V K := Subring.subset_closure (.inr ⟨i, rfl⟩)
theorem aux_sym_1813 : T.aux_sym_2745 V K ≤ m.A V K := fun _ h => Subring.subset_closure (.inl h)
theorem aux_mem_lem_1651 (c : m.κ →₀ ℕ) : m.aux_sym_176 c ∈ m.A V K := prod_mem fun i _ => pow_mem (m.aux_mem_lem_1810 V i) _
variable {V}
theorem aux_sym_3826 {c : aux_sym_4014} (h : (c : ℂ) ∈ V) : algebraMap aux_sym_4014 T.R c ∈ m.A V ⊤ := m.aux_sym_1813 V ⟨c, ⟨h, trivial⟩, rfl⟩
theorem aux_sym_4136 {S : Subring T.R} (c : ∀ c : aux_sym_4014, (c : ℂ) ∈ V → algebraMap aux_sym_4014 T.R c ∈ S) (z : ∀ i, m.z i ∈ S) : m.A V K ≤ S :=
  Subring.closure_le.2 (by rintro _ (⟨b, a, rfl⟩ | ⟨i, rfl⟩); exacts [c b a.1, z i])
theorem aux_le_lem_2611 : m.A V K ≤ m.A V ⊤ := m.aux_sym_4136 (fun _ => m.aux_sym_3826) (m.aux_mem_lem_1810 V)
theorem aux_mem_lem_2490 (h : f ∈ m.A V K) : f ∈ T.aux_sym_35 m.Γ :=
  m.aux_sym_4136 (S := (aux_sym_4831 m.Γ).toSubring) (fun c _ => (aux_sym_4831 m.Γ).algebraMap_mem c) m.aux_sym_961 h
theorem aux_sym_7997 : f ∈ m.B V A ↔ f ∈ T.aux_sym_35 A ∧ IsIntegral (m.A V ⊤) f :=
  ⟨fun h => (Subring.closure_le (t := (aux_sym_4831 A).toSubring ⊓ (integralClosure (m.A V ⊤) T.R).toSubring)).2 (fun _ => id) h,
    fun h => Subring.subset_closure h⟩
theorem aux_le_lem_1756 (l : A ≤ m.Γ) : m.A V ⊤ ≤ m.B V A := fun f h =>
  m.aux_sym_7997.2 ⟨fun g a => m.aux_mem_lem_2490 h g (l a), isIntegral_algebraMap (x := (⟨f, h⟩ : m.A V ⊤))⟩
theorem aux_mem_lem_276 {L : Type} [Field L] (ψ : T.R →+* L) (O : ValuationSubring L) (h : ∀ a ∈ m.A V K, ψ a ∈ O)
    (i : IsIntegral (m.A V K) f) : ψ f ∈ O :=
  mem_of_alg_hom_lem_6 (R := O) (i.map_of_comp_eq ((ψ.comp (m.A V K).subtype).codRestrict O fun a => h a a.2) ψ rfl) O fun a => a.2
theorem aux_mem_lem_930 {x : T.X} (h : ∀ i, T.ev x (m.z i) ∈ V) : ∀ a ∈ m.A V K, T.ev x a ∈ V :=
  m.aux_sym_4136 (S := V.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c a => show T.ev x _ ∈ V by rw [AlgHom.commutes]; exact a) h
theorem of_ring_hom_lem_82 {m' : T.aux_sym_6412} (Φ : T.R →+* T.R) (h : ∀ a ∈ m.A V K, IsIntegral (m'.A V K) (Φ a)) (i : IsIntegral (m.A V K) f) :
    IsIntegral (m'.A V K) (Φ f) := isIntegral_trans (A := integralClosure (m'.A V K) T.R) _
  (i.map_of_comp_eq ((Φ.comp (m.A V K).subtype).codRestrict (integralClosure (m'.A V K) T.R) fun a => h a a.2) Φ rfl)
theorem aux_lem_26099 (a : g ∈ m.Γ) (i : IsIntegral (m.A V K) f) : IsIntegral (m.A V K) (T.ρ g f) :=
  i.map_of_comp_eq (.id _) (T.ρ g : T.R →+* T.R) (RingHom.ext fun b => (m.aux_mem_lem_2490 b.2 g a).symm)
theorem coeff_mem_lem_2 (h : f ∈ m.A V ⊤) (j : ℕ) : (T.aux_sym_9676 f).coeff j ∈ m.A V ⊤ := by
  obtain ⟨P, e⟩ := m.aux_sym_4136 (S := (mapRingHom (m.A V ⊤).subtype).range.comap (T.aux_sym_9676 : T.R →+* T.R[X]))
    (fun c a => ⟨monomial 0 ⟨_, m.aux_sym_3826 a⟩, (map_monomial _).trans (aux_eq_lem_15515 (alg_hom_lem_50 c)).symm⟩)
    (fun i => ⟨monomial 1 ⟨_, m.aux_mem_lem_1810 V i⟩, (map_monomial _).trans (aux_eq_lem_15515 (m.aux_sym_7014 i)).symm⟩) h
  exact (congrArg (coeff · j) e).symm.trans (coeff_map _ j) ▸ (P.coeff j).2
theorem aux_lem_1806 (c : m.κ →₀ ℕ) : T.aux_sym_235 c.degree (m.aux_sym_176 c) := fun s x => by
  simp only [aux_sym_176, Finsupp.prod, map_prod, map_pow, fun i => m.aux_sym_7014 i s x, mul_pow, pow_one, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]; rfl

structure AuxNs34 (A : Subgroup T.G) : Prop where
  op : A ∈ T.Op
  le : A ≤ m.Γ
  aux_sym_2804 : (A.subgroupOf m.Γ).Normal
abbrev aux_sym_3717 (A : Subgroup T.G) := m.Γ ⧸ A.subgroupOf m.Γ
theorem aux_lem_28116 (h : A ∈ T.Op) : Finite (m.aux_sym_3717 A) :=
  haveI : (A.subgroupOf m.Γ).FiniteIndex := ⟨m.op.2 A h⟩
  Subgroup.finite_quotient_of_finiteIndex
theorem i_inf_mem_of_subgroup_lem {ι : Type} [Finite ι] (B : ι → Subgroup T.G) (h : ∀ i, B i ∈ T.Op) : m.Γ ⊓ ⨅ i, B i ∈ T.Op := by
  haveI := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, m.Γ ⊓ s.inf B ∈ T.Op by simpa only [Finset.inf_univ_eq_iInf] using this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simpa using m.op.1
  | cons i s _ a => rw [Finset.inf_cons, inf_left_comm]; exact (T.up _ (h i)).2.1 _ a
theorem aux_sym_5843 (h : A ∈ T.Op) : ∃ B ≤ A, m.AuxNs34 B := by
  haveI := m.aux_lem_28116 h
  refine ⟨(A.subgroupOf m.Γ).normalCore.map m.Γ.subtype, ?_, (T.up _ (m.i_inf_mem_of_subgroup_lem (fun q : m.aux_sym_3717 A => A.map (MulAut.conj q.out.1).toMonoidHom)
    fun q => (T.up A h).2.2 _)).1 _ fun g a => ⟨⟨g, a.1⟩, fun b => ?_, rfl⟩, Subgroup.map_subtype_le _, ?_⟩
  · rintro _ ⟨g, a, rfl⟩; exact Subgroup.normalCore_le (A.subgroupOf m.Γ) a
  · obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) b⁻¹
    obtain ⟨u, c, rfl⟩ := Subgroup.mem_iInf.1 a.2 (b⁻¹ : m.Γ)
    simpa [Subgroup.mem_subgroupOf, e, mul_assoc] using A.mul_mem t.2 (A.mul_mem c (A.inv_mem t.2))
  · rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective m.Γ.subtype_injective]; infer_instance
theorem aux_lem_22754 {ι : Type} [Finite ι] (f : ι → T.R) : ∃ A, m.AuxNs34 A ∧ ∀ i, f i ∈ T.aux_sym_35 A := by
  choose B a b using fun i => T.aux_sym_10587 (f i)
  obtain ⟨A, l, h⟩ := m.aux_sym_5843 (m.i_inf_mem_of_subgroup_lem B a)
  exact ⟨A, h, fun i g k => b i g (Subgroup.mem_iInf.1 (l k).2 i)⟩
theorem norm (P : T.R[X]) : ∃ (ι : Type) (_ : Fintype ι) (g : ι → m.Γ), (∃ i, P.map (T.ρ (g i) : T.R →+* T.R) = P) ∧
    ∀ n, (∏ i, P.map (T.ρ (g i) : T.R →+* T.R)).coeff n ∈ T.aux_sym_35 m.Γ := by
  obtain ⟨A, l, h⟩ := m.aux_lem_22754 fun n : P.support => P.coeff n
  haveI := m.aux_lem_28116 l.op
  haveI := Fintype.ofFinite (m.aux_sym_3717 A)
  have o : ∀ g : m.Γ, P.map (T.ρ (g : m.aux_sym_3717 A).out : T.R →+* T.R) = P.map (T.ρ g : T.R →+* T.R) := fun g => Polynomial.ext fun n => by
    obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) g
    by_cases c : n ∈ P.support
    · simp only [coeff_map, e]; exact (aux_eq_lem_12397 _ _ _).trans (congrArg _ (h ⟨n, c⟩ _ t.2))
    · simp only [coeff_map, notMem_support_iff.1 c, map_zero]
  refine ⟨m.aux_sym_3717 A, inferInstance, Quotient.out, ⟨_, (o 1).trans (Polynomial.ext fun n => by simp)⟩, fun n g a =>
    (coeff_map (T.ρ g : T.R →+* T.R) n).symm.trans (congrArg (coeff · n) ?_)⟩
  rw [Polynomial.map_prod]
  refine Fintype.prod_equiv (MulAction.toPerm (⟨g, a⟩ : m.Γ)) _ _ fun q => ?_
  rw [MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out, o, Polynomial.map_map]
  exact congrArg P.map (RingHom.ext fun f => (aux_eq_lem_12397 _ _ f).symm)
theorem aux_decl_124 (f : T.R) : ∃ P : T.R[X], P.Monic ∧ P.eval f = 0 ∧ ∀ n, P.coeff n ∈ T.aux_sym_35 m.Γ ∧
    ∀ S : Subring T.R, (∀ g ∈ m.Γ, T.ρ g f ∈ S) → P.coeff n ∈ S := by
  obtain ⟨ι, _, g, ⟨i, e⟩, h⟩ := m.norm (Polynomial.X - C f)
  refine ⟨_, monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C f).map _, ?_, fun n => ⟨h n, fun S k => ?_⟩⟩
  · rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [e])]
  · have : (∏ i, (Polynomial.X - C (⟨_, k _ (g i).2⟩ : S))).map S.subtype = ∏ i, (Polynomial.X - C f).map (T.ρ (g i) : T.R →+* T.R) := by
      simp [Polynomial.map_prod]
    exact this ▸ coeff_map S.subtype n ▸ Subtype.property _
theorem aux_lem_30255 (h : f ∈ T.aux_sym_35 m.Γ) : f ∈ m.A ⊤ ⊤ := by
  induction (m.full f).1 h using Algebra.adjoin_induction with
  | mem x a => exact Subring.subset_closure (.inr a)
  | algebraMap c => exact m.aux_sym_3826 trivial
  | add a b i j p q => exact add_mem (p ((m.full _).2 i)) (q ((m.full _).2 j))
  | mul a b i j p q => exact mul_mem (p ((m.full _).2 i)) (q ((m.full _).2 j))
theorem aux_lem_5776 (f : T.R) : IsIntegral (m.A ⊤ ⊤) f := let ⟨_, a, b, c⟩ := m.aux_decl_124 f; of_poly_subring_lem _ a (fun n => m.aux_lem_30255 (c n).1) b

variable {m} (l : m.AuxNs34 A) (V)
include l
theorem AuxNs34.aux_sym_472 (a : g ∈ m.Γ) (h : f ∈ m.B V A) : T.ρ g f ∈ m.B V A := m.aux_sym_7997.2 ⟨fun t k => by
  have := (m.aux_sym_7997.1 h).1 _ (l.aux_sym_2804.conj_mem' ⟨t, l.le k⟩ k ⟨g, a⟩)
  rw [← aux_eq_lem_28 g (T.ρ t _), ← aux_eq_lem_12397 g⁻¹, ← aux_eq_lem_12397 (g⁻¹ * t)]; exact congrArg _ this, m.aux_lem_26099 a (m.aux_sym_7997.1 h).2⟩
@[reducible] def AuxNs34.aux_sym_175 : Group (m.aux_sym_3717 A) := haveI := l.aux_sym_2804; inferInstance
@[reducible] def AuxNs34.aux_sym_47 : letI := l.aux_sym_175; MulSemiringAction (m.aux_sym_3717 A) (m.B V A) :=
  haveI := l.aux_sym_2804
  .compHom _ (QuotientGroup.lift (A.subgroupOf m.Γ) (⟨⟨fun g => (T.ρ g : T.R →+* T.R).restrict _ _ fun _ => l.aux_sym_472 V g.2,
    RingHom.ext fun f => Subtype.ext (by simp)⟩, fun g g' => RingHom.ext fun f => Subtype.ext (aux_eq_lem_12397 _ _ _)⟩ :
      m.Γ →* (m.B V A →+* m.B V A)) fun g a => RingHom.ext fun f => Subtype.ext ((m.aux_sym_7997.1 f.2).1 _ a))
theorem AuxNs34.AuxNs334 : ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : MulSemiringAction G (m.B V A)) (q : m.Γ →* G),
    Function.Surjective q ∧ (∀ g, q g = 1 ↔ g.1 ∈ A) ∧ Nat.card G = A.relIndex m.Γ ∧
      ∀ (g : m.Γ) (b : m.B V A), q g • b = ⟨_, l.aux_sym_472 V g.2 b.2⟩ :=
  haveI := l.aux_sym_2804; haveI := m.aux_lem_28116 l.op
  ⟨_, l.aux_sym_175, .ofFinite _, l.aux_sym_47 V, QuotientGroup.mk' _, QuotientGroup.mk'_surjective _, QuotientGroup.eq_one_iff, rfl, fun _ _ => rfl⟩
theorem AuxNs34.conj {S k : Type} [CommRing S] [CommRing k] [IsDomain k] (i : S →+* m.B V A) (φ : m.B V A →+* k) (ψ : S →+* k)
    (z : ∀ s, i s = 0 → ψ s = 0) (h : ∀ b : m.B V A, b.1 ∈ T.aux_sym_35 m.Γ → ∃ s, i s = b ∧ ψ s = φ b) :
    ∃ g, ∃ a : g ∈ m.Γ, ∀ s, ψ s = φ ⟨_, l.aux_sym_472 V a (i s).2⟩ := by
  letI := l.aux_sym_175; letI := l.aux_sym_47 V; haveI := m.aux_lem_28116 l.op
  obtain ⟨q, e⟩ := AuxNs462.T.conj (G := m.aux_sym_3717 A) i φ ψ z fun b k => h b fun g a => congrArg Subtype.val (k (⟨g, a⟩ : m.Γ))
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨g, g.2, e⟩
omit l
variable (m)
theorem aux_sym_9066 {S : Type} [CommRing S] [Algebra aux_sym_4014 S] (i : S →ₐ[aux_sym_4014] T.R) (ψ : S →ₐ[aux_sym_4014] ℂ) (o : A ∈ T.Op) (a : ∀ s, i s ∈ T.aux_sym_35 A)
    (z : ∀ s, i s = 0 → ψ s = 0) (y : m.κ → S) (e : ∀ k, i (y k) = m.z k) (c : ∃ c ∈ m.χ, ∀ k ∈ c.support, ψ (y k) ≠ 0) :
    ∃ x, ∀ s, ψ s = T.ev x (i s) := by
  have e' : ∀ P, i (MvPolynomial.aeval y P) = MvPolynomial.aeval m.z P := fun P => by
    rw [MvPolynomial.comp_aeval_apply]; simp only [e]
  obtain ⟨x, hx⟩ := (m.aux_sym_8060 fun k => ψ (y k)).2 ⟨c, fun P h => (MvPolynomial.comp_aeval_apply _ _ _).symm.trans (z _ ((e' P).trans h))⟩
  obtain ⟨B, b, l⟩ := m.aux_sym_5843 o
  obtain ⟨g, r, h⟩ := l.conj ⊤ (i.toRingHom.codRestrict _ fun s => m.aux_sym_7997.2 ⟨fun g k => a s g (b k), m.aux_lem_5776 _⟩)
    ((T.ev x : T.R →+* ℂ).comp (Subring.subtype _)) ψ.toRingHom (fun s h => z s (congrArg Subtype.val h)) fun f h => by
      obtain ⟨P, q⟩ := (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 h)
      refine ⟨_, Subtype.ext ((e' P).trans q), (MvPolynomial.comp_aeval_apply _ _ _).trans (.trans ?_ (congrArg (T.ev x) q))⟩
      rw [hx]; exact (MvPolynomial.comp_aeval_apply _ _ _).symm
  exact ⟨g⁻¹ • x, fun s => (h s).trans (aux_eq_lem_303 g x _)⟩
include m in
theorem aux_sym_9136 (I : Ideal T.R) (h : f ∉ I.radical) : ∃ ψ : T.R →ₐ[aux_sym_4014] ℂ, ψ f ≠ 0 ∧ ∀ a ∈ I, ψ a = 0 := by
  have i : (MvPolynomial.aeval (R := aux_sym_4014) m.z).toRingHom.IsIntegral := fun a => by
    obtain ⟨P, p, q, r⟩ := m.aux_decl_124 a
    obtain ⟨Q, rfl, -, k⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := (MvPolynomial.aeval (R := aux_sym_4014) m.z).toRingHom) P).2
      fun n => (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 (r n).1)) p
    exact ⟨Q, k, (eval_map _ _).symm.trans q⟩
  haveI := isJacobsonRing_of_isIntegral' _ i
  rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf] at h
  push Not at h
  obtain ⟨M, ⟨a, b⟩, c⟩ := h
  haveI := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ i M
  haveI : Algebra.IsIntegral aux_sym_4014 (T.R ⧸ M) := ⟨by
    letI := Ideal.Quotient.field (M.comap (MvPolynomial.aeval (R := aux_sym_4014) m.z).toRingHom)
    haveI := finite_of_finite_type_of_isJacobsonRing aux_sym_4014 (_ ⧸ M.comap (MvPolynomial.aeval (R := aux_sym_4014) m.z).toRingHom)
    have := ((algebraMap_isIntegral_iff (R := aux_sym_4014)).2 inferInstance).trans _ _ (i.quotient (I := M))
    rwa [show RingHom.comp _ _ = algebraMap aux_sym_4014 (T.R ⧸ M) from RingHom.ext fun c =>
      congrArg (Ideal.Quotient.mk M) ((MvPolynomial.aeval m.z).commutes c)] at this⟩
  letI := Ideal.Quotient.field M
  obtain ⟨φ⟩ := alg_hom_complex_nonempty_lem_2 (T.R ⧸ M)
  exact ⟨φ.comp (Ideal.Quotient.mkₐ aux_sym_4014 M), (map_ne_zero φ).2 (mt Ideal.Quotient.eq_zero_iff_mem.1 c), fun x k =>
    (map_eq_zero φ).2 (Ideal.Quotient.eq_zero_iff_mem.2 (a k))⟩
theorem aux_lem_6059 {L : Type} [Field L] (ψ : T.R →+* L) {c : m.κ →₀ ℕ} : ψ (m.aux_sym_176 c) ≠ 0 ↔ ∀ i ∈ c.support, ψ (m.z i) ≠ 0 := by
  rw [aux_sym_176, Finsupp.prod, map_prod, Finset.prod_ne_zero_iff]
  exact forall₂_congr fun i a => by rw [map_pow, pow_ne_zero_iff (Finsupp.mem_support_iff.1 a)]
theorem aux_sym_6549 (o : A ∈ T.Op) (s : Set T.R) (a : s ⊆ T.aux_sym_35 A) (b : f ∈ T.aux_sym_35 A) (h : ∀ x, (∀ u ∈ s, T.ev x u = 0) → T.ev x f = 0)
    {c : m.κ →₀ ℕ} (k : c ∈ m.χ) : m.aux_sym_176 c * f ∈ (Ideal.span s).radical := by_contra fun n => by
  obtain ⟨ψ, p, q⟩ := m.aux_sym_9136 _ n
  rw [map_mul, mul_ne_zero_iff] at p
  obtain ⟨x, e⟩ := m.aux_sym_9066 (aux_sym_4831 (A ⊓ m.Γ)).val (ψ.comp (Subalgebra.val _)) ((T.up A o).2.1 _ m.op.1) (fun s => s.2)
    (fun s z => (congrArg ψ z).trans (map_zero ψ)) (fun i => ⟨_, fun g r => m.aux_sym_961 i g r.2⟩) (fun _ => rfl)
    ⟨c, k, (m.aux_lem_6059 ψ.toRingHom).1 p.1⟩
  exact p.2 ((e ⟨f, fun g r => b g r.1⟩).trans (h x fun u r => (e ⟨u, fun g t => a r g t.1⟩).symm.trans (q u (Ideal.subset_span r))))
theorem aux_sym_10556 (o : A ∈ T.Op) (le : A ≤ m.Γ) (a : g ∈ m.Γ) {x : T.X} (h : ∀ f ∈ T.aux_sym_35 A, T.ev (g • x) f = T.ev x f) : g ∈ A := by
  obtain ⟨t, b, e⟩ := m.sep A o le x _ h
  rwa [← inv_mul_eq_one.1 (m.free (t⁻¹ * g) (mul_mem (inv_mem (le b)) a) x 1 (by rw [mul_smul, e, inv_smul_smul, one_smul]))]

end aux_sym_6412
end aux_sym_6671.aux_sym_4702.aux_sym_6157
