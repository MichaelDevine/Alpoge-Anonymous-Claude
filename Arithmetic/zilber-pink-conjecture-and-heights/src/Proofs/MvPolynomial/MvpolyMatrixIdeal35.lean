import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly150

set_option autoImplicit false

noncomputable section
namespace AuxNs893.P
open aux_sym_9078 aux_sym_2832 Matrix Complex MvPolynomial
open aux_sym_3620 (aux_sym_6058 E aux_sym_8248 Le)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 ht aux_sym_638 complexDef_631 auxDef_6)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M R : ℕ}

def mvpolyComplexFinsetDef_12 (g r M b : ℕ) : Prop := ∀ c₀ : aux_sym_3063 g r M, ∃ 𝓔 : Finset (MvPolynomial (Option (aux_sym_3063 g r M)) ℤ),
  (∀ f ∈ 𝓔, aux_sym_3096.aux_sym_4958 f b (2 ^ b) ∧ ∀ T ∈ aux_sym_10858 g r, aux_sym_2832.co M T c₀ ≠ 0 →
    aeval (fun o : Option (aux_sym_3063 g r M) => o.elim (aux_sym_7288.aux_sym_9820 M) (F.aux_sym_138 (aux_sym_2832.co M) c₀ T)) f = 0) ∧
  ∀ x : aux_sym_3063 g r M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (aux_sym_3063 g r M) => o.elim (aux_sym_7288.aux_sym_9820 M) x) f = 0) → aux_sym_10349 (aux_sym_1465 g M) x →
    ∃ T ∈ aux_sym_10858 g r, aux_sym_2832.co M T c₀ ≠ 0 ∧ F.aux_sym_138 (aux_sym_2832.co M) c₀ T = x

theorem aux_lem_7989 {𝔲 : Sub r} (D : AuxNs462 g r M 𝔲) (i₀ : Fin D.n) {x y : aux_sym_3063 g r M → ℂ} (h : aux_sym_5591 x y) :
    aux_sym_5591 (aux_sym_176 D.α x) (aux_sym_176 D.α y) := by
  obtain ⟨s, s0, rfl⟩ := h
  refine ⟨s ^ (D.α i₀).degree, pow_ne_zero _ s0, funext fun i => ?_⟩
  simp only [aux_sym_176, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← (D.hom i i₀).1, Finsupp.degree_apply]

theorem aux_lem_28682 {κ : Type} {x y : κ → ℂ} (h : aux_sym_5591 x y) (i : κ) : y i ≠ 0 ↔ x i ≠ 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  simp [s0]

theorem aux_sym_7565 (eq : mvpolyComplexFinsetDef_12 g r M R) {𝔲 : Sub r} (D : AuxNs462 g r M 𝔲) (dg : ∀ i, (D.α i).degree + 1 ≤ R) {p : aux_sym_3628 (g + r)}
    (hp : p ∈ aux_sym_10858 g r) (off : aux_sym_10349 (aux_sym_1465 g M) (aux_sym_2832.co M p)) {c : aux_sym_3063 g r M} (hc : aux_sym_2832.co M p c ≠ 0) {i₀ : Fin D.n}
    (hi : D.θ p i₀ ≠ 0) {σ : Type} {S ξ : σ → ℂ}
    (rel : ∀ f : MvPolynomial σ ℤ, aux_sym_3096.aux_sym_4958 f R (2 ^ R) → aeval S f = 0 → aeval ξ f = 0) (ne : ∀ i, S i ≠ 0 → ξ i ≠ 0)
    {aux_sym_7502 : σ} {aux_sym_9982 : aux_sym_3063 g r M → σ} {h_step_42991 : Fin D.n → σ} (hz : S aux_sym_7502 = aux_sym_7288.aux_sym_9820 M) (hz' : ξ aux_sym_7502 = aux_sym_7288.aux_sym_9820 M)
    (hx : S ∘ aux_sym_9982 = F.aux_sym_138 (aux_sym_2832.co M) c p) (hy : S ∘ h_step_42991 = F.aux_sym_138 D.θ i₀ p) :
    ∃ T ∈ aux_sym_10858 g r, aux_sym_5591 (aux_sym_2832.co M T) (ξ ∘ aux_sym_9982) ∧ D.θ T i₀ ≠ 0 ∧ F.aux_sym_138 D.θ i₀ T = ξ ∘ h_step_42991 := by
  obtain ⟨𝓔, e1, e2⟩ := eq c
  have p1 : aux_sym_5591 (aux_sym_2832.co M p) (S ∘ aux_sym_9982) := hx ▸ aux_lem_28525 hc
  have nz : ∀ k, aux_sym_2832.co M p k ≠ 0 → (ξ ∘ aux_sym_9982) k ≠ 0 := fun k h => ne _ ((aux_lem_28682 p1 k).2 h)
  have el : ∀ t : σ → ℂ, (t ∘ fun o : Option (aux_sym_3063 g r M) => o.elim aux_sym_7502 aux_sym_9982) = fun o => o.elim (t aux_sym_7502) (t ∘ aux_sym_9982) :=
    fun t => funext fun o => by cases o <;> rfl
  obtain ⟨T, t1, t2, aux_sym_9222⟩ := e2 (ξ ∘ aux_sym_9982) (fun f hf => by
      have := rel _ (aux_lem_27216 (e1 f hf).1 fun o => o.elim aux_sym_7502 aux_sym_9982) (by
        rw [aeval_rename, el, hz, hx]; exact (e1 f hf).2 p hp hc)
      rwa [aeval_rename, el, hz'] at this)
    ⟨off.1.imp fun U h => ⟨h.1, Finset.prod_ne_zero_iff.2 fun k hk => nz _ (Finset.prod_ne_zero_iff.1 h.2 k hk)⟩,
      fun o => (off.2 o).imp fun k => nz _⟩
  have p2 : aux_sym_5591 (aux_sym_2832.co M T) (ξ ∘ aux_sym_9982) := aux_sym_9222 ▸ aux_lem_28525 t2
  have m0 : aux_sym_176 D.α (ξ ∘ aux_sym_9982) i₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun k hk => pow_ne_zero _ (nz k fun z =>
    Finset.prod_ne_zero_iff.1 hi k hk (show aux_sym_2832.co M p k ^ _ = 0 by
      rw [z]; exact zero_pow (Finsupp.mem_support_iff.1 hk)))
  refine ⟨T, t1, p2, (aux_lem_28682 (aux_lem_7989 D i₀ p2) i₀).1 m0, funext fun i => ?_⟩
  have ev : ∀ t : σ → ℂ, aeval t (X (h_step_42991 i) * rename aux_sym_9982 (monomial (D.α i₀) (1 : ℤ)) - rename aux_sym_9982 (monomial (D.α i) 1)) =
      (t ∘ h_step_42991) i * aux_sym_176 D.α (t ∘ aux_sym_9982) i₀ - aux_sym_176 D.α (t ∘ aux_sym_9982) i := fun t => by
    simp only [map_sub, map_mul, aeval_X, aeval_rename, aeval_monomial, map_one, one_mul, aux_sym_176, Function.comp_apply]
  have := rel _ (((((aux_sym_3096.aux_sym_4958.X (h_step_42991 i)).mul (aux_lem_27216 (aux_lem_8133 (D.α i₀)) aux_sym_9982)).mono (by have := dg i₀; omega) le_rfl).aux_sym_60
    ((aux_lem_27216 (aux_lem_8133 (D.α i)) aux_sym_9982).mono (by have := dg i; omega) le_rfl)).mono le_rfl (by
      have := le_self_pow₀ (one_le_two (α := ℝ)) (show R ≠ 0 by have := dg i; omega)
      linarith)) (by
    rw [ev, hy, sub_eq_zero, ← eq_div_iff ((aux_lem_28682 (aux_lem_7989 D i₀ p1) i₀).2 hi)]
    exact (congrFun (eq_of_complex_lem_200 (aux_lem_7989 D i₀ p1)) (i, i₀)).symm)
  rw [ev, sub_eq_zero, ← eq_div_iff m0] at this
  exact (congrFun (eq_of_complex_lem_200 (aux_lem_7989 D i₀ p2)) (i, i₀)).symm.trans this.symm

structure AuxNs2746 (g r M R : ℕ) where
  (𝔲 aux_sym_2540 : Sub r)
  D : AuxNs462 g r M 𝔲
  D₁ : AuxNs462 g r M aux_sym_2540
  (𝔮 𝔟 h_step_15204 : Lie (g + r))
  (p q : aux_sym_3628 (g + r))
  (m n m' b : ℕ)
  𝒢 : Set (MvPolynomial (Fin m ⊕ Fin D.n) ℤ)
  𝒬 : Set (MvPolynomial (Fin n ⊕ aux_sym_3063 g r M × aux_sym_3063 g r M) ℤ)
  a : Fin m' → ℂ
  e₁ : Fin m → Fin m'
  e₂ : Fin n → Fin m'
  e₃ : Fin m'
  (c c' : aux_sym_3063 g r M)
  i : Fin D.n
  i' : Fin D₁.n
  G : AuxStruct184
  l : aux_sym_3875
  rk : aux_sym_8642
  eq : mvpolyComplexFinsetDef_12 g r M R
  off : ∀ T ∈ aux_sym_10858 g r, aux_sym_10349 (aux_sym_1465 g M) (aux_sym_2832.co M T)
  al : D.aux_sym_9507 ∧ D₁.aux_sym_9507
  aux_sym_7125 : ∀ T ∈ aux_sym_10858 g r, D.aux_sym_7125 T = aux_sym_2832.aux_sym_332 F.aux_sym_4014 (D.θ T) ∧ D₁.aux_sym_7125 T = aux_sym_2832.aux_sym_332 F.aux_sym_4014 (D₁.θ T)
  aux_sym_7136 : ∀ T T', aux_sym_2832.aux_sym_7570 𝔮 T → T' ∈ aux_sym_2832.aux_sym_179 𝔟 T → aux_sym_2832.aux_sym_7570 h_step_15204 T' → subfieldComplexDef_11 F.aux_sym_4014 (D.θ T) (D₁.θ T')
  dg : (∀ i, (D.α i).degree + 1 ≤ R) ∧ ∀ i, (D₁.α i).degree + 1 ≤ R
  sl : AuxNs386 𝔮 𝔟 h_step_15204 aux_sym_2540
  hu : aux_decl_215 g 𝔲 ≤ 𝔟
  hp : aux_sym_2832.aux_sym_7570 𝔮 p
  hq : aux_sym_2832.aux_sym_7570 h_step_15204 q
  aux_sym_9366 : q ∈ aux_sym_2832.aux_sym_179 𝔟 p
  full : aux_sym_2832.aux_sym_5355 𝔟 p ≤ aux_sym_2832.aux_sym_5355 (𝔟 ⊓ aux_sym_2974 𝔲 p) p
  hb : 2 * b ≤ R
  h𝒢 : AuxNs2430 b 𝒢
  aux_sym_4563 : AuxNs2430 b 𝒬
  pair : ∀ p ∈ aux_sym_10858 g r, ∀ p' ∈ aux_sym_10858 g r, (∀ F ∈ 𝒬, aeval (Sum.elim (a ∘ e₂) fun k : aux_sym_3063 g r M × aux_sym_3063 g r M =>
    aux_sym_2832.co M p k.1 * aux_sym_2832.co M p' k.2) F = 0) ↔ ∃ δ ∈ aux_sym_5353 g r M, ∃ δ' ∈ aux_sym_5353 g r M,
      aux_sym_2832.aux_sym_7570 𝔮 (aux_sym_47 δ.1 p) ∧ aux_sym_2832.aux_sym_7570 h_step_15204 (aux_sym_47 δ'.1 p') ∧ aux_sym_47 δ'.1 p' ∈ aux_sym_2832.aux_sym_179 𝔟 (aux_sym_47 δ.1 p)
  alg : ∀ i, a i ∈ F.aux_sym_4014
  aux_sym_9820 : a e₃ = aux_sym_7288.aux_sym_9820 M
  mem : p ∈ AuxNs473 (aux_sym_10858 g r) D.θ 𝒢 (a ∘ e₁)
  aux_sym_9867 : ¬ D.AuxNs156 (AuxNs473 (aux_sym_10858 g r) D.θ 𝒢 (a ∘ e₁)) p
  ne : aux_sym_2832.co M p c ≠ 0 ∧ aux_sym_2832.co M q c' ≠ 0 ∧ D.θ p i ≠ 0 ∧ D₁.θ q i' ≠ 0

theorem aux_sym_2810 (G : AuxStruct184) {𝔲 : Sub r} {D : AuxNs462 g r M 𝔲} (al : D.aux_sym_9507) {T τ : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r)
    (h : τ ∈ D.aux_decl_367 F.aux_sym_4014 T) : D.aux_sym_3558 (D.aux_sym_251 τ) ≤ D.aux_sym_3558 (D.aux_sym_251 T) :=
  D.aux_lem_17863 G ((al.1.least τ h.1).2 ⟨(al.1.least T hT).1.1,
    ((G.f.fld_2746 _ _ _ D.θ D.𝒯 _ _ _ _ D.model al.1).2.1 F.aux_sym_4014 inferInstance T hT).1 h⟩)

namespace AuxNs2746
variable (s : AuxNs2746 g r M R)
def x : aux_sym_3063 g r M → ℂ := F.aux_sym_138 (aux_sym_2832.co M) s.c s.p
def x' : aux_sym_3063 g r M → ℂ := F.aux_sym_138 (aux_sym_2832.co M) s.c' s.q
def y : Fin s.D.n → ℂ := F.aux_sym_138 s.D.θ s.i s.p
def y' : Fin s.D₁.n → ℂ := F.aux_sym_138 s.D₁.θ s.i' s.q

theorem aux_sym_216 {T T' : aux_sym_3628 (g + r)} (h : aux_sym_2832.aux_sym_7570 s.𝔮 T) (h' : aux_sym_2832.aux_sym_7570 s.h_step_15204 T') (w : T' ∈ aux_sym_2832.aux_sym_179 s.𝔟 T)
    (v : T ∈ AuxNs473 (aux_sym_10858 g r) s.D.θ s.𝒢 (s.a ∘ s.e₁)) (lo : s.p ∈ s.D.aux_decl_367 F.aux_sym_4014 T)
    (sd : s.D₁.aux_sym_3558 (s.D₁.aux_sym_251 T') ≤ s.D₁.aux_sym_3558 (s.D₁.aux_sym_251 s.q) + s.D₁.aux_sym_7125 T') : s.D.aux_sym_7125 T = 0 ∧ s.D₁.aux_sym_7125 T' = 0 := by
  have r1 := aux_le_lem_6591 s.rk (s.D.aux_sym_82 h.1) (s.D₁.aux_sym_82 h'.1) (s.aux_sym_7136 T T' h w h')
  rw [← (s.aux_sym_7125 T h.1).1, ← (s.aux_sym_7125 T' h'.1).2] at r1
  suffices z : s.D.aux_sym_7125 T = 0 from ⟨z, by omega⟩
  by_contra z
  refine s.aux_sym_9867 ⟨s.D.aux_decl_367 F.aux_sym_4014 T, ((s.G.f.fld_1557 _ _ _ s.D.θ s.D.𝒯 s.D.model).2 (s.al.1.1.sub _ s.al.1.1.top).2 F.aux_sym_4014
    inferInstance T h.1).1, lo, aux_lem_18486 ((of_mvpoly_subfield_lem_4 _ s.D.θ s.h𝒢 le_rfl (a := s.a ∘ s.e₁) fun i => s.alg _).aux_decl_184
      subset_rfl) v,
    Nat.one_le_iff_ne_zero.2 z, fun τ hτ => (aux_sym_2810 s.G s.al.1 h.1 hτ).trans ?_⟩
  show _ ≤ s.D.aux_sym_3558 (s.D.aux_sym_251 s.p) + s.D.aux_sym_7125 T
  obtain ⟨a1, a2, -⟩ := s.l.fld_1646 g r _ _ _ _ _ _ _ s.sl s.hu h w h'
  obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := s.l.fld_1646 g r _ _ _ _ _ _ _ s.sl s.hu s.hp s.aux_sym_9366 s.hq
  have c1 := s.hp.aux_eq_lem_13396 s.l h
  have c2 := s.hq.aux_eq_lem_13396 s.l h'
  have aux_sym_10146 := aux_le_lem_2017 (inf_le_left : s.𝔟 ⊓ aux_sym_2974 s.𝔲 T ≤ s.𝔟) T
  have aux_sym_10046 := s.full
  have d1 := AuxNs462.finrank_eq_lem_9 s.l s.al.1 h.1
  have d2 := AuxNs462.finrank_eq_lem_9 s.l s.al.1 s.hp.1
  have d3 := AuxNs462.finrank_eq_lem_9 s.l s.al.2 h'.1
  have aux_sym_5663 := AuxNs462.finrank_eq_lem_9 s.l s.al.2 s.hq.1
  omega

theorem gen {σ : Type} [Fintype σ] {S : σ → ℂ} {I : Ideal (MvPolynomial σ ℂ)} (hI : auxDef_9977 R S I)
    (ia : Fin s.m' → σ) (aux_sym_9982 h_step_6201 : aux_sym_3063 g r M → σ) (h_step_42991 : Fin s.D.n → σ)
    (h_step_20733 : Fin s.D₁.n → σ) (ha : S ∘ ia = s.a) (hx : S ∘ aux_sym_9982 = s.x) (hx' : S ∘ h_step_6201 = s.x') (hy : S ∘ h_step_42991 = s.y)
    (hy' : S ∘ h_step_20733 = s.y') (aux_sym_2745 : ∀ i, X (ia i) - C (s.a i) ∈ I) :
    ∃ (ξ : σ → ℂ) (T T' : aux_sym_3628 (g + r)), (∀ P ∈ I, eval ξ P = 0) ∧ (∀ P, Over F.aux_sym_4014 P → eval ξ P = 0 → P ∈ I) ∧
      aux_sym_2832.aux_sym_7570 s.𝔮 T ∧ aux_sym_2832.aux_sym_7570 s.h_step_15204 T' ∧ T' ∈ aux_sym_2832.aux_sym_179 s.𝔟 T ∧ T ∈ AuxNs473 (aux_sym_10858 g r) s.D.θ s.𝒢 (s.a ∘ s.e₁) ∧
      s.p ∈ s.D.aux_decl_367 F.aux_sym_4014 T ∧ (s.D.θ T s.i ≠ 0 ∧ F.aux_sym_138 s.D.θ s.i T = ξ ∘ h_step_42991) ∧
      s.D₁.θ T' s.i' ≠ 0 ∧ F.aux_sym_138 s.D₁.θ s.i' T' = ξ ∘ h_step_20733 := by
  obtain ⟨ξ, z, aux_sym_10007⟩ := s.G.f.fld_1575 σ I F.aux_sym_4014 hI.1 complex_lem_71
  replace z : ∀ P ∈ I, eval ξ P = 0 := fun P h => (mem_zeroLocus_iff.1 z P h :)
  have rel : ∀ f : MvPolynomial σ ℤ, aux_sym_3096.aux_sym_4958 f R (2 ^ R) → aeval S f = 0 → aeval ξ f = 0 := fun f a b =>
    (eval_eq_lem_112 ξ f).symm.trans (z _ (hI.2.2 f a b))
  have ne : ∀ i, S i ≠ 0 → ξ i ≠ 0 := fun i h k =>
    h ((eval_X i).symm.trans (hI.2.1 _ (aux_sym_10007 _ (mvpoly_complex_of_subfield_lem_2 _ i) ((eval_X i).trans k))))
  have aux_sym_10896 : ξ ∘ ia = s.a := funext fun i => by simpa [sub_eq_zero] using z _ (aux_sym_2745 i)
  have aux_sym_7014 : S (ia s.e₃) = _ := (congrFun ha s.e₃).trans s.aux_sym_9820
  have aux_sym_619 : ξ (ia s.e₃) = _ := (congrFun aux_sym_10896 s.e₃).trans s.aux_sym_9820
  obtain ⟨T, t1, t2, aux_sym_9222, aux_sym_8421⟩ := aux_sym_7565 s.eq s.D s.dg.1 s.hp.1 (s.off _ s.hp.1) s.ne.1 s.ne.2.2.1 rel ne aux_sym_7014 aux_sym_619 hx hy
  obtain ⟨T', u1, aux_sym_8753, aux_sym_10939, u4⟩ := aux_sym_7565 s.eq s.D₁ s.dg.2 s.hq.1 (s.off _ s.hq.1) s.ne.2.1 s.ne.2.2.2 rel ne aux_sym_7014 aux_sym_619 hx' hy'
  have aux_sym_8407 := s.hb
  have pp : ∀ {x y x' y' : aux_sym_3063 g r M → ℂ}, aux_sym_5591 x y → aux_sym_5591 x' y' →
      aux_sym_5591 (fun k : aux_sym_3063 g r M × aux_sym_3063 g r M => x k.1 * x' k.2) fun k => y k.1 * y' k.2 := by
    rintro x _ x' _ ⟨c, c0, rfl⟩ ⟨c', h_step_5013, rfl⟩
    exact ⟨c * c', mul_ne_zero c0 h_step_5013, funext fun k => mul_mul_mul_comm _ _ _ _⟩
  obtain ⟨δ, d1, δ', d2, d3, aux_sym_5663, aux_sym_6133⟩ := (s.pair T t1 T' u1).1 fun P hP => by
    obtain ⟨aux_sym_6886, k, hk⟩ := s.aux_sym_4563 P hP
    have ev : ∀ t : σ → ℂ, aeval t (aeval (Sum.elim (fun i => X (ia (s.e₂ i))) fun k : aux_sym_3063 g r M × aux_sym_3063 g r M =>
        (X (aux_sym_9982 k.1) * X (h_step_6201 k.2) : MvPolynomial σ ℤ)) P) =
        aeval (Sum.elim ((t ∘ ia) ∘ s.e₂) fun k : aux_sym_3063 g r M × aux_sym_3063 g r M => (t ∘ aux_sym_9982) k.1 * (t ∘ h_step_6201) k.2) P := fun t => by
      rw [comp_aeval_apply]
      refine congrArg (fun u => aeval u P) (funext fun i => ?_)
      rcases i with i | i <;> simp
    rw [← aeval_iff_of_mvpoly_complex_lem_2 _ hk (pp t2 aux_sym_8753), ← aux_sym_10896, ← ev]
    refine rel _ (of_mvpoly_lem_48 (b' := s.b) ((aux_sym_6886.comp (E := 2) le_rfl ?_).mono le_rfl (by simp)) aux_sym_8407 (by omega)) ?_
    · rintro (i | i)
      exacts [(aux_sym_3096.aux_sym_4958.X _).mono one_le_two le_rfl, ((aux_sym_3096.aux_sym_4958.X _).mul (aux_sym_3096.aux_sym_4958.X _)).mono le_rfl (one_mul _).le]
    · rw [ev, ha, hx, hx', x, x', aeval_iff_of_mvpoly_complex_lem_2 _ hk (pp (aux_lem_28525 s.ne.1) (aux_lem_28525 s.ne.2.1))]
      exact (s.pair _ s.hp.1 _ s.hq.1).2 ⟨1, one_mem _, 1, one_mem _, by
        simpa only [aux_sym_324] using And.intro s.hp (And.intro s.hq s.aux_sym_9366)⟩ P hP
  have aux_sym_1323 := s.D.aux_lem_21341 s.G s.l d1 t1
  have aux_sym_1492 := s.D₁.aux_lem_21341 s.G s.l d2 u1
  have aux_sym_4257 : aux_sym_5591 (s.D.θ T) (ξ ∘ h_step_42991) := aux_sym_8421 ▸ aux_lem_28525 aux_sym_9222
  have aux_sym_9620 : aux_sym_5591 (s.D.θ s.p) (S ∘ h_step_42991) := by rw [hy]; exact aux_lem_28525 s.ne.2.2.1
  refine ⟨ξ, _, _, z, aux_sym_10007, d3, aux_sym_5663, aux_sym_6133, ⟨d3.1, fun P hP => ?_⟩, ⟨s.hp.1, ?_⟩, ⟨(aux_lem_28682 aux_sym_1323 _).2 aux_sym_9222,
    Eq.trans (funext fun i => congrFun (eq_of_complex_lem_200 aux_sym_1323) (i, s.i)) aux_sym_8421⟩, (aux_lem_28682 aux_sym_1492 _).2 aux_sym_10939,
    Eq.trans (funext fun i => congrFun (eq_of_complex_lem_200 aux_sym_1492) (i, s.i')) u4⟩
  · obtain ⟨aux_sym_6886, k, hk⟩ := s.h𝒢 P hP
    have ev : ∀ t : σ → ℂ, aeval t (rename (Sum.elim (ia ∘ s.e₁) h_step_42991) P) =
        aeval (Sum.elim ((t ∘ ia) ∘ s.e₁) (t ∘ h_step_42991)) P := fun t => by
      rw [aeval_rename, Sum.comp_elim]
      rfl
    rw [aeval_iff_of_mvpoly_complex_lem_2 _ hk aux_sym_1323, ← aeval_iff_of_mvpoly_complex_lem_2 _ hk aux_sym_4257, ← aux_sym_10896, ← ev]
    refine rel _ (of_mvpoly_lem_48 (aux_lem_27216 aux_sym_6886 _) (by omega) (by omega)) ?_
    rw [ev, ha, aeval_iff_of_mvpoly_complex_lem_2 _ hk aux_sym_9620]
    exact s.mem.2 P hP
  · rintro _ ⟨k, P, hk, o, rfl⟩ h
    have := hI.2.1 _ (aux_sym_10007 _ (aux_lem_13773 o h_step_42991) (by rw [eval_rename, eval_iff_of_mvpoly_complex_lem_3 hk aux_sym_4257, ← eval_iff_of_mvpoly_complex_lem_3 hk aux_sym_1323]; exact h))
    rwa [eval_rename, eval_iff_of_mvpoly_complex_lem_3 hk aux_sym_9620] at this

theorem aux_sym_6069 {σ : Type} {S ξ : σ → ℂ} {I : Ideal (MvPolynomial σ ℂ)} (hI : auxDef_9977 R S I)
    (aux_sym_10007 : ∀ P, Over F.aux_sym_4014 P → eval ξ P = 0 → P ∈ I) {j : σ} (h : ξ j ∈ F.aux_sym_4014) : X j - C (S j) ∈ I := by
  have m := aux_sym_10007 _ (of_subfield_complex_lem j h) (by simp)
  have e : S j = ξ j := by simpa [sub_eq_zero] using hI.2.1 _ m
  rwa [e]

theorem aux_mem_lem_530 {I} (hI : auxDef_9977 R (Sum.elim (Sum.elim s.a s.y') (Sum.elim (Sum.elim s.x s.x') s.y)) I)
    (aux_sym_2745 : ∀ i, X (.inl i) - C (Sum.elim s.a s.y' i) ∈ I) (j : Fin s.D.n) : X (.inr (.inr j)) - C (s.y j) ∈ I := by
  obtain ⟨ξ, T, T', z, aux_sym_10007, a1, a2, a3, aux_sym_6438, aux_sym_6135, ⟨-, aux_sym_1912⟩, a7, aux_sym_10581⟩ := s.gen hI (fun i => .inl (.inl i))
    (fun i => .inr (.inl (.inl i))) (fun i => .inr (.inl (.inr i))) (fun i => .inr (.inr i)) (fun i => .inl (.inr i))
    rfl rfl rfl rfl rfl fun i => aux_sym_2745 (.inl i)
  have e : F.aux_sym_138 s.D₁.θ s.i' T' = s.y' := aux_sym_10581.trans (funext fun i => by simpa [sub_eq_zero] using z _ (aux_sym_2745 (.inr i)))
  have k := (s.aux_sym_216 a1 a2 a3 aux_sym_6438 aux_sym_6135 (le_add_right (aux_sym_2810 s.G s.al.2 s.hq.1 ⟨a2.1, by
    rintro _ ⟨k, P, hk, -, rfl⟩ h
    exact (eval_iff_of_mvpoly_complex_lem_3 hk (aux_lem_28525 a7)).1 (by rw [e]; exact (eval_iff_of_mvpoly_complex_lem_3 hk (aux_lem_28525 s.ne.2.2.2)).2 h)⟩))).1
  rw [(s.aux_sym_7125 T a1.1).1, iff_of_subfield_complex_lem_3 s.rk (s.D.aux_sym_82 a1.1)] at k
  exact aux_sym_6069 hI aux_sym_10007 (j := .inr (.inr j)) ((congrFun aux_sym_1912 j).subst (motive := (· ∈ F.aux_sym_4014)) (k s.i j))

theorem aux_mem_lem_109 (aux_sym_7712 : ∀ j, s.y j ∈ F.aux_sym_4014) {I}
    (hI : auxDef_9977 R (Sum.elim (Sum.elim s.a s.y) (Sum.elim (Sum.elim s.x s.x') s.y')) I)
    (aux_sym_2745 : ∀ i, X (.inl i) - C (Sum.elim s.a s.y i) ∈ I) (j : Fin s.D₁.n) : X (.inr (.inr j)) - C (s.y' j) ∈ I := by
  obtain ⟨ξ, T, T', z, aux_sym_10007, a1, a2, a3, -, -, ⟨aux_sym_6135, aux_sym_1912⟩, -, aux_sym_10581⟩ := s.gen hI (fun i => .inl (.inl i))
    (fun i => .inr (.inl (.inl i))) (fun i => .inr (.inl (.inr i))) (fun i => .inl (.inr i)) (fun i => .inr (.inr i))
    rfl rfl rfl rfl rfl fun i => aux_sym_2745 (.inl i)
  have e : F.aux_sym_138 s.D.θ s.i T = s.y := aux_sym_1912.trans (funext fun i => by simpa [sub_eq_zero] using z _ (aux_sym_2745 (.inr i)))
  have k := aux_le_lem_6591 s.rk (s.D.aux_sym_82 a1.1) (s.D₁.aux_sym_82 a2.1) (s.aux_sym_7136 T T' a1 a3 a2)
  rw [(iff_of_subfield_complex_lem_3 s.rk (s.D.aux_sym_82 a1.1)).2 fun c i => (congrFun (eq_of_complex_lem_200 (aux_lem_28525 aux_sym_6135)) (i, c)).subst
    (motive := (· ∈ F.aux_sym_4014)) (by rw [e]; exact div_mem (aux_sym_7712 i) (aux_sym_7712 c)), Nat.le_zero,
    iff_of_subfield_complex_lem_3 s.rk (s.D₁.aux_sym_82 a2.1)] at k
  exact aux_sym_6069 hI aux_sym_10007 (j := .inr (.inr j)) ((congrFun aux_sym_10581 j).subst (motive := (· ∈ F.aux_sym_4014)) (k s.i' j))

def aux_sym_359 (R' : ℕ) : Set (MvPolynomial (Fin s.m' ⊕ Fin s.D₁.n) ℤ) := {P | (aux_sym_3096.aux_sym_4958 P R' (2 ^ R') ∧
  ∃ k : ℕ, P.IsWeightedHomogeneous (wt _ _) k) ∧ aeval (Sum.elim s.a (s.D₁.θ s.q)) P = 0}

theorem lift (aux_sym_1573 : AuxNs4987) (hR : aux_sym_6058 R) (c1 : Fintype.card (Fin s.m' ⊕ Fin s.D₁.n) ≤ R)
    (c2 : Fintype.card ((aux_sym_3063 g r M ⊕ aux_sym_3063 g r M) ⊕ Fin s.D.n) ≤ R) :
    ¬ s.D₁.AuxNs156 (AuxNs473 (aux_sym_10858 g r) s.D₁.θ (s.aux_sym_359 (E 3 R)) s.a) s.q := by
  rintro ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648, h_step_39768⟩
  obtain ⟨pr, hz, -⟩ := ((s.G.f.fld_710 _ _ _ s.D₁.θ s.D₁.𝒯 s.D₁.model).2 s.i').1 W aux_sym_3055 ⟨_, aux_sym_2416, s.ne.2.2.2⟩
  have aux_sym_9440 : ∀ P, P ∈ F.aux_sym_3151 s.D₁.θ s.i' W ↔ ∀ τ ∈ W, s.D₁.θ τ s.i' ≠ 0 → eval (F.aux_sym_138 s.D₁.θ s.i' τ) P = 0 := fun P =>
    ⟨fun h τ a b => (mem_vanishingIdeal_iff.1 h _ ⟨τ, ⟨a, b⟩, rfl⟩ :),
      fun h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, ⟨a, b⟩, rfl⟩; exact h τ a b)⟩
  obtain ⟨I, hI, aux_sym_9054⟩ := aux_sym_1573 _ _ R hR c1 c2 (Sum.elim s.a s.y') (Sum.elim (Sum.elim s.x s.x') s.y)
    ((F.aux_sym_3151 s.D₁.θ s.i' W).comap (aux_sym_8367 s.a)) ⟨Ideal.comap_isPrime _ _, fun P h =>
      (eval_eq_of_mvpoly_complex_lem_24 _ _ P).symm.trans ((aux_sym_9440 _).1 (Ideal.mem_comap.1 h) _ aux_sym_2416 s.ne.2.2.2),
      fun f a b => Ideal.mem_comap.2 <| (aux_sym_9440 _).2 fun τ t1 t2 => by
        obtain ⟨P, p1, p2, aux_sym_838⟩ := mvpoly_complex_eq_lem_13 aux_sym_3096.aux_sym_2249.aux_decl_287 a s.i'
        have aux_sym_6150 : Le 0 (E 2 R) (E 2 R) := Le.aux_decl_256 le_rfl
        rw [eval_eq_of_mvpoly_complex_lem_24, eval_eq_lem_112, ← aux_sym_838 _ _ (div_self t2), aeval_iff_of_mvpoly_complex_lem_2 _ p2 (aux_lem_28525 t2)]
        refine (aux_sym_9490 t1).2 P ⟨⟨p1.mono (aux_sym_3620.aux_sym_302 hR (aux_sym_6150.add aux_sym_6150).mono) ?_, _, p2⟩, ?_⟩
        · refine (Nat.cast_le.2 (le_trans (aux_sym_3620.aux_sym_302 (k := 2) hR (Le.mono (j := 5) ?_))
            Nat.lt_two_pow_self.le)).trans_eq (by push_cast; rfl)
          exact Le.mul (Le.add (Le.aux_decl_256 le_rfl) Le.aux_sym_373) (Le.mul (Le.pow (aux_sym_6150.add Le.aux_sym_373) (Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 2 c1)))
            (Le.pow Le.aux_sym_373 (Le.aux_decl_256 le_rfl)))
        · rw [← aeval_iff_of_mvpoly_complex_lem_2 _ p2 (aux_lem_28525 s.ne.2.2.2), aux_sym_838 _ _ (div_self s.ne.2.2.2)]
          exact b⟩
  obtain ⟨ξ, T, T', z, aux_sym_10007, a1, a2, a3, aux_sym_6438, aux_sym_6135, -, a7, aux_sym_10581⟩ := s.gen hI (fun i => .inl (.inl i))
    (fun i => .inr (.inl (.inl i))) (fun i => .inr (.inl (.inr i))) (fun i => .inr (.inr i)) (fun i => .inl (.inr i))
    rfl rfl rfl rfl rfl fun i => by
      have := (aux_sym_9054 (X (.inl i) - C (s.a i))).2 (by simp [Ideal.mem_comap, aux_sym_8367])
      rwa [map_sub, rename_X, rename_C] at this
  have up : ∀ Q, rename (fun i => Sum.inl (Sum.inr i)) Q ∈ I ↔ Q ∈ F.aux_sym_3151 s.D₁.θ s.i' W := fun Q => by
    have := aux_sym_9054 (rename Sum.inr Q)
    rw [rename_rename, Ideal.mem_comap, aux_sym_8367, bind₁_rename, Sum.elim_comp_inr, bind₁_X_left] at this
    exact this
  have m1 : T' ∈ W := hz.subset ⟨a2.1, fun Q hQ k hk => (eval_iff_of_mvpoly_complex_lem_3 hk (aux_lem_28525 a7)).1 (by
    rw [aux_sym_10581, ← eval_rename]; exact z _ ((up Q).2 hQ))⟩
  have aux_sym_1112 : s.D₁.aux_sym_3558 W ≤ s.D₁.aux_sym_7125 T' := s.D₁.aux_lem_17863 s.G fun τ t => ⟨(hz.superset t).1, by
    rintro _ ⟨k, Q, hk, o, rfl⟩ h
    exact (hz.superset t).2 Q ((up Q).1 (aux_sym_10007 _ (aux_lem_13773 o _) (by
      rw [eval_rename, ← aux_sym_10581]; exact (eval_iff_of_mvpoly_complex_lem_3 hk (aux_lem_28525 a7)).2 h))) k hk⟩
  have := (s.aux_sym_216 a1 a2 a3 aux_sym_6438 aux_sym_6135 ((h_step_39768 T' m1).trans (Nat.add_le_add_left aux_sym_1112 _))).2
  exact absurd (aux_sym_4648.trans aux_sym_1112) (by omega)

end AuxNs2746
end AuxNs893.P
