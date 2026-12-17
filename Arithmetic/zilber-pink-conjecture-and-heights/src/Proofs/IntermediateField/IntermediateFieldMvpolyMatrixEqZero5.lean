import Proofs.Derivation.DerivationMvpolyMatrixDefs2
import Proofs.MvPolynomial.MvpolyMatrixDetEq65

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_6671.aux_sym_67.W
open MvPolynomial Set Function Matrix aux_sym_6671.AuxNs6506 aux_sym_6671.aux_sym_4702
variable {a : aux_sym_3344} {A B : Subgroup a.G} {w w' k j : ℕ} {f g f' g' h : a.H} {κ : Type} {θ : κ → a.H} {γ : a.G}

scoped instance : IsAlgClosed aux_sym_4014 := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
theorem aux_sym_8264 (h : ∀ y, a.ev y f = 0) : f = 0 := a.den f fun y _ => h y
theorem aux_sym_4985 (a : aux_sym_3344) : Nonempty a.Y := by_contra fun n => one_ne_zero (aux_sym_8264 (f := 1) fun y => (n ⟨y⟩).elim)
theorem aux_lem_6664 (u : a.AuxStruct153 A w f) (v : a.AuxStruct153 A w' g) : a.AuxStruct153 A (w + w') (f * g) := fun γ m => by
  rw [pow_add, map_mul, mul_mul_mul_comm, u γ m, v γ m]
theorem aux_sym_7250 (u : a.AuxStruct153 A w f) (n : ℕ) : a.AuxStruct153 A (w * n) (f ^ n) := fun γ m => by rw [pow_mul, map_pow, ← mul_pow, u γ m]
theorem aux_lem_5041 (u : a.AuxStruct153 A w f) (l : B ≤ A) : a.AuxStruct153 B w f := fun γ m => u γ (l m)
theorem aeval_of_mvpoly_complex_lem_9 [Finite κ] (u : ∀ i, a.AuxStruct153 A w (θ i)) {P : MvPolynomial κ ℂ} (p : P.IsHomogeneous j) :
    a.AuxStruct153 A (w * j) (aeval θ P) := fun γ m => by
  rw [pow_mul, mul_comm, show a.π γ (aeval θ P) = _ from comp_aeval_apply θ (a.π γ).toAlgHom P, ← aeval_eq_of_mvpoly_lem_43 p]
  exact congrArg (aeval · P) (_root_.funext fun i => (mul_comm _ _).trans (u i γ m))
theorem aux_lem_5688 (b : a.AuxStruct50 A w θ) (i : κ) : a.AuxStruct153 A w (θ i) :=
  mul_one w ▸ (b.full 1 _).2 ⟨X i, isHomogeneous_X ℂ i, (aeval_X θ i).symm⟩
def aux_sym_3604 (A : Subgroup a.G) (w : ℕ) (f g : a.H) : Prop :=
  (A ∈ a.Op ∧ a.AuxStruct153 A w g ∧ g ≠ 0) ∧ a.AuxStruct153 A w f ∧ ∀ y ∈ a.cm, a.ev y f / a.ev y g ∈ aux_sym_4014
theorem aux_sym_3604.mul (u : aux_sym_3604 A w f g) (v : aux_sym_3604 B w' f' g') : aux_sym_3604 (A ⊓ B) (w + w') (f * f') (g * g') :=
  ⟨⟨(a.up A u.1.1).2.1 B v.1.1, aux_lem_6664 (aux_lem_5041 u.1.2.1 inf_le_left) (aux_lem_5041 v.1.2.1 inf_le_right), mul_ne_zero u.1.2.2 v.1.2.2⟩,
    aux_lem_6664 (aux_lem_5041 u.2.1 inf_le_left) (aux_lem_5041 v.2.1 inf_le_right), fun y m => by
      rw [map_mul, map_mul, mul_div_mul_comm]; exact mul_mem (u.2.2 y m) (v.2.2 y m)⟩
theorem aux_lem_2872 (u : A ∈ a.Op ∧ a.AuxStruct153 A w g ∧ g ≠ 0) : aux_sym_3604 A w g g := ⟨u, u.2.1, fun y _ => by
  by_cases z : a.ev y g = 0 <;> simp [z]⟩
theorem aux_sym_3604.add (u : aux_sym_3604 A w f g) (v : aux_sym_3604 A w f' g) : aux_sym_3604 A w (f + f') g := ⟨u.1, fun γ m => by
  rw [map_add, mul_add, u.2.1 γ m, v.2.1 γ m], fun y m => by rw [map_add, add_div]; exact add_mem (u.2.2 y m) (v.2.2 y m)⟩
structure AuxStruct23 (a : aux_sym_3344) where
  M : Type
  [aux_sym_6060 : Field M]
  [aH : Algebra a.H M]
  [fr : IsFractionRing a.H M]
  [aux_sym_905 : Algebra ℂ M]
  [t1 : IsScalarTower ℂ a.H M]
  F : Type
  [aux_sym_5389 : Field F]
  [aux_sym_624 : Algebra aux_sym_4014 F]
  [aux_sym_2996 : Algebra F M]
  [t2 : IsScalarTower aux_sym_4014 F M]
  mem : ∀ x, x ∈ (algebraMap F M).range ↔ ∃ A w f g, aux_sym_3604 A w f g ∧ x * algebraMap a.H M g = algebraMap a.H M f
  δ : Fin a.n → M → M
  aux_sym_1508 : ∀ p, aux_sym_1806 (RingHom.id M) (δ p) ∧ ∀ f, δ p (algebraMap a.H M f) = algebraMap a.H M (a.d p f)
  ρ : a.G →* (M ≃ₐ[ℂ] M)
  aux_sym_7672 : ∀ γ f, ρ γ (algebraMap a.H M f) = algebraMap a.H M (a.π γ f)
attribute [instance] AuxStruct23.aux_sym_6060 AuxStruct23.aH AuxStruct23.fr AuxStruct23.aux_sym_905 AuxStruct23.t1 AuxStruct23.aux_sym_5389 AuxStruct23.aux_sym_624 AuxStruct23.aux_sym_2996 AuxStruct23.t2
theorem aux_lem_20909 (o : A ∈ a.Op) : Nonempty (AuxStruct23 a) := by
  let M := FractionRing a.H
  have n := IsFractionRing.injective a.H M
  have := charZero_of_injective_algebraMap (algebraMap ℂ M).injective
  choose ψ e using fun p => aux_sym_1806.hom (i := algebraMap a.H M) (δ := fun f => algebraMap a.H M (a.d p f))
    ⟨by simp, by simp [mul_comm]⟩
  choose δ d1 d2 using fun p => aux_eq_lem_16258 n (ψ p) fun f => (e p f).1
  let F : Subalgebra aux_sym_4014 M :=
    { carrier := {x | ∃ A w f g, aux_sym_3604 A w f g ∧ x * algebraMap a.H M g = algebraMap a.H M f}
      mul_mem' := by
        rintro _ _ ⟨_, _, _, _, u, p⟩ ⟨_, _, _, _, v, q⟩
        exact ⟨_, _, _, _, u.mul v, by rw [map_mul, map_mul, ← p, ← q]; ring⟩
      add_mem' := by
        rintro _ _ ⟨_, _, _, _, u, p⟩ ⟨_, _, _, _, v, q⟩
        exact ⟨_, _, _, _, (u.mul (aux_lem_2872 v.1)).add ((aux_lem_2872 u.1).mul v), by simp only [map_add, map_mul, ← p, ← q]; ring⟩
      algebraMap_mem' := fun c => ⟨A, 0, algebraMap ℂ _ c.1, 1, ⟨⟨o, fun _ _ => by simp, one_ne_zero⟩, fun _ _ => by simp,
        fun _ _ => by simp⟩, by rw [map_one, mul_one]; rfl⟩ }
  refine ⟨⟨M, F.toIntermediateField fun x ⟨A, w, f, g, u, p⟩ => ?_, fun x => ⟨by rintro ⟨y, rfl⟩; exact y.2,
    fun u => ⟨⟨x, u⟩, rfl⟩⟩,
    δ, fun p => ⟨d1 p, fun f => (d2 p f).trans (e p f).2⟩, (IsFractionRing.fieldEquivOfAlgEquivHom ℂ M).comp a.π,
    fun γ f => IsFractionRing.fieldEquivOfAlgEquiv_algebraMap ℂ M M _ f⟩⟩
  by_cases z : x = 0
  · rw [z, _root_.inv_zero]
    exact zero_mem F
  exact ⟨A, w, g, f, ⟨⟨u.1.1, u.2.1, (map_ne_zero_iff _ n).1 (p ▸ mul_ne_zero z ((map_ne_zero_iff _ n).2 u.1.2.2))⟩, u.1.2.1,
    fun y m => inv_div (a.ev y f) _ ▸ inv_mem (u.2.2 y m)⟩, by rw [← p, inv_mul_cancel_left₀ z]⟩

namespace AuxStruct23
variable (S : AuxStruct23 a)
abbrev ι : a.H →+* S.M := algebraMap _ _
abbrev ψ : S.F →+* S.M := algebraMap _ _
theorem inj : Injective S.ι := IsFractionRing.injective _ _
theorem aux_sym_82 (h : f ≠ 0) : S.ι f ≠ 0 := (map_ne_zero_iff _ S.inj).2 h
instance : CharZero S.F := charZero_of_injective_algebraMap (algebraMap aux_sym_4014 S.F).injective
theorem den (x : κ → S.F) (s : Finset κ) : ∃ A w g, (A ∈ a.Op ∧ a.AuxStruct153 A w g ∧ g ≠ 0) ∧
    ∀ i ∈ s, ∃ f, aux_sym_3604 A w f g ∧ S.ψ (x i) * S.ι g = S.ι f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact let ⟨A, w, _, g, u, _⟩ := (S.mem 1).1 (one_mem _); ⟨A, w, g, u.1, nofun⟩
  | insert i s _ ih =>
    obtain ⟨A, w, g, u, h⟩ := ih
    obtain ⟨B, w', f', g', v, e⟩ := (S.mem _).1 ⟨x i, rfl⟩
    exact ⟨_, _, _, ((aux_lem_2872 u).mul v).1, (Finset.forall_mem_insert ..).2 ⟨⟨_, (aux_lem_2872 u).mul v, by
      rw [map_mul, map_mul, ← e, mul_left_comm]⟩, fun l m => (h l m).elim fun f p => ⟨_, p.1.mul (aux_lem_2872 v.1), by
        rw [map_mul, map_mul, ← p.2, mul_assoc]⟩⟩⟩
theorem aux_eq_lem_205 (c : ℂ) (f : a.H) : S.ι (c • f) = algebraMap ℂ S.M c * S.ι f :=
  (map_smul (IsScalarTower.toAlgHom ℂ a.H S.M) c f).trans (Algebra.smul_def _ _)
theorem aux_eq_lem_13089 (c : aux_sym_4014) (x : S.F) : S.ψ (c • x) = algebraMap ℂ S.M c.1 * S.ψ x :=
  (map_smul (IsScalarTower.toAlgHom aux_sym_4014 S.F S.M) c x).trans (Algebra.smul_def _ _)
theorem aux_decl_188 (Λ : ℂ →ₗ[aux_sym_4014] aux_sym_4014) : ∃ L : S.M →ₗ[S.F] S.F, aux_sym_1158 Λ L := proj (fun _ s c x e Λ => by
  obtain ⟨A, w, g, u, h⟩ := S.den x s
  choose! f q p using h
  have r : ∀ c : _ → ℂ, S.ι (∑ i ∈ s, c i • f i) = (∑ i ∈ s, algebraMap ℂ S.M (c i) * S.ψ (x i)) * S.ι g := fun c => by
    rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i m => by rw [S.aux_eq_lem_205, ← p i m, mul_assoc]
  have z := S.inj ((r c).trans ((mul_eq_zero_of_left e _).trans (map_zero _).symm))
  have := (mul_eq_zero_iff_left u.2.2).1 (a.den (g * ∑ i ∈ s, (Λ (c i)).1 • f i) fun y m => (map_mul _ _ _).trans
    (mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => by
      choose! v aux_sym_6589 using fun i (b : i ∈ s) => show ∃ v : aux_sym_4014, a.ev y (f i) = v * a.ev y g from
        ⟨⟨_, (q i b).2.2 y m⟩, (div_mul_cancel₀ _ n).symm⟩
      have t : ∀ c : _ → ℂ, a.ev y (∑ i ∈ s, c i • f i) = (∑ i ∈ s, v i • c i) * a.ev y g := fun c => by
        rw [map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i b => by rw [map_smul, aux_sym_6589 i b]; exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
      have := congrArg Λ ((mul_eq_zero_iff_right n).1 ((t c).symm.trans (by rw [z, map_zero])))
      simp only [map_sum, map_smul, map_zero] at this
      exact (t _).trans (mul_eq_zero_of_left (by simpa [IntermediateField.smul_def] using congrArg Subtype.val this) _))))
  refine S.ψ.injective ((mul_left_inj' (S.aux_sym_82 u.2.2)).1 ?_)
  simp only [map_sum, aux_eq_lem_13089, ← r, this, map_zero, zero_mul]) Λ
theorem aeval_eq_of_mvpoly_complex_lem_9 (θ : κ → a.H) (P : MvPolynomial κ ℂ) : S.ι (aeval θ P) = aeval (fun i => S.ι (θ i)) P :=
  comp_aeval_apply θ (IsScalarTower.toAlgHom ℂ a.H S.M) P
theorem aux_sym_242 (c : a.AuxNs3202 k) (x : Fin (a.n + 1) → S.F) : ¬ AlgebraicIndependent aux_sym_4014 x := fun i => by
  obtain ⟨A, w, g, u, h⟩ := S.den x Finset.univ
  choose f q p using fun i => h i (Finset.mem_univ i)
  obtain ⟨j, P, p0, p1, p2⟩ := (c.2 A u.1).2 w (fun o => o.elim g f) (Option.rec u.2.1 fun i => (q i).2.1)
  obtain ⟨Λ, n⟩ := linear_map_aeval_ne_zero_of_mvpoly_lem (k := aux_sym_4014) ((aeval_X_left_apply P).trans_ne p0)
  obtain ⟨L, l⟩ := S.aux_decl_188 Λ
  refine aux_sym_3706 (aux_lem_15153 Λ p1) (fun z => n (by rw [z, map_zero])) (algebraicIndependent_iff.1 i _ ?_)
  rw [comp_aeval_apply, ← l.aux_decl_338, (mul_eq_zero_iff_right (pow_ne_zero j (S.aux_sym_82 u.2.2))).1 ((aeval_eq_of_mvpoly_lem_43 p1 _ _).symm.trans
    (Eq.trans (congrArg (aeval · P) (_root_.funext (Option.rec (by simp) fun i => by simp [p])))
      ((S.aeval_eq_of_mvpoly_complex_lem_9 _ P).symm.trans ((congrArg _ p2).trans (map_zero _))))), map_zero]
def aux_sym_165 (t : Fin a.n → S.M) : S.M := (of fun p b => S.δ p (t b)).det
theorem aux_sym_271 (c : a.AuxNs3202 k) {t : Fin a.n → S.F} (h : S.aux_sym_165 (fun b => S.ψ (t b)) ≠ 0) : ∃ D, AuxNs165 aux_sym_4014 t D := by
  have i : AlgebraicIndependent aux_sym_4014 t := .of_comp (IsScalarTower.toAlgHom aux_sym_4014 S.F S.M) (aux_lem_17946
    (D := fun b y => ∑ p, (of fun p b => S.δ p (S.ψ (t b)))⁻¹ b p * S.δ p y) (fun b => ⟨fun _ _ => by
      simp only [(S.aux_sym_1508 _).1.1, mul_add, Finset.sum_add_distrib], fun _ _ => by
      simp only [(S.aux_sym_1508 _).1.2, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm]⟩)
    (fun _ c => Finset.sum_eq_zero fun p _ => mul_eq_zero_of_right _ ((congrArg _ (IsScalarTower.algebraMap_apply ℂ a.H S.M
      c.1)).trans (((S.aux_sym_1508 p).2 _).trans (by simp)))) fun b c => (congrFun₂ (nonsing_inv_mul _ h.isUnit) b c).trans (by
        simp only [one_apply, eq_comm]))
  choose ψ e using fun b => aux_sym_1806.hom (i := (aeval (R := aux_sym_4014) t).toRingHom) (δ := fun p => aeval t (pderiv b p))
    ⟨by simp, by simp [mul_comm]⟩
  choose D d1 d2 using fun b => aux_eq_lem_16258 (i := (aeval (R := aux_sym_4014) t).toRingHom) i (ψ b) fun p => (e b p).1
  exact ⟨D, fun y => by_contra fun n => S.aux_sym_242 c _ (((i.option_iff_transcendental y).2 n).comp _
    (_root_.finSuccEquiv a.n).injective), d1, fun b c => by
      simpa [e, pderiv_X, Pi.single_apply, apply_ite (aeval t)] using d2 b (X c)⟩
theorem aux_eq_lem_4934 (γ : a.G) (t : Fin a.n → S.M) : S.aux_sym_165 (fun b => S.ρ γ (t b)) = S.ι (a.j γ) * S.ρ γ (S.aux_sym_165 t) := by
  obtain ⟨B, e, h⟩ := a.ch γ
  have := charZero_of_injective_algebraMap (algebraMap ℂ a.H).injective
  rw [aux_sym_165, aux_sym_165, ← e, RingHom.map_det, AlgEquiv.map_det, ← det_mul]
  exact congrArg _ (Matrix.ext fun p b => sub_eq_zero.1 (aux_sym_1806.aux_sym_299 (A := a.H) (i := (S.ρ γ).toRingEquiv.toRingHom)
    (δ := fun x => S.δ p (S.ρ γ x) - ∑ q, S.ι (B p q) * S.ρ γ (S.δ q x)) ⟨fun _ _ => by
      simp only [map_add, (S.aux_sym_1508 _).1.1, mul_add, Finset.sum_add_distrib]; ring, fun _ _ => by
      simp [(S.aux_sym_1508 _).1.2, mul_add, Finset.sum_add_distrib, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc,
        mul_left_comm (S.ι _)]
      ring⟩ (S.ρ γ).injective (fun f => by simp [S.aux_sym_7672, (S.aux_sym_1508 _).2, h])
    ((IsLocalization.isAlgebraic S.M (nonZeroDivisors a.H)).1 _)))
theorem aux_eq_lem_2726 {f : Fin (a.n + 1) → a.H} (n : f 0 ≠ 0) {u : Fin (a.n + 1) → S.F} (h : ∀ i, S.ψ (u i) * S.ι (f 0) = S.ι (f i)) :
    S.ι (a.aux_decl_357 f) = S.ι (f 0) ^ (a.n + 1) * S.aux_sym_165 fun b => S.ψ (u b.succ) := by
  rw [aux_sym_165, ← det_lem_17 S.δ (fun p => (S.aux_sym_1508 p).1) (fun i => S.ψ (u i)) ((mul_eq_right₀ (S.aux_sym_82 n)).1 (h 0)), aux_sym_3344.aux_decl_357, RingHom.map_det]
  exact congrArg _ (Matrix.ext fun i l => by cases l using Fin.cases <;> simp [h, (S.aux_sym_1508 _).2])
theorem aux_sym_138 (b : a.AuxStruct50 A w θ) {l : κ} (n : θ l ≠ 0) (i : κ) : ∃ u, S.ψ u * S.ι (θ l) = S.ι (θ i) :=
  ((S.mem (S.ι (θ i) / S.ι (θ l))).2 ⟨A, w, _, _, ⟨⟨b.op.1, aux_lem_5688 b l, n⟩, aux_lem_5688 b i, fun y m => b.alg y m i l⟩,
    div_mul_cancel₀ _ (S.aux_sym_82 n)⟩).imp fun u e => by rw [e, div_mul_cancel₀ _ (S.aux_sym_82 n)]
end AuxStruct23

structure aux_sym_7370 (a : aux_sym_3344) (k : ℕ) extends AuxStruct23 a where
  cof : a.AuxNs3202 k
  t : Fin a.n → F
  D : Fin a.n → F → F
  co : AuxNs165 aux_sym_4014 t D
  ω : M
  aux_sym_3848 : ω ≠ 0 ∧ ω = toAuxStruct23.aux_sym_165 fun b => toAuxStruct23.ψ (t b)
  aux_sym_7843 : a.j 1 = 1 ∧ ∀ γ γ', a.j (γ * γ') = a.j γ * a.π γ (a.j γ')
  π : a.G → F →+* F
  fld_2406 : ∀ γ x, toAuxStruct23.ψ (π γ x) = ρ γ (toAuxStruct23.ψ x)
theorem aux_ne_zero_lem_587 (b : a.AuxStruct50 A w θ) : ∃ I, θ (I 0) ≠ 0 ∧ a.aux_decl_357 (θ ∘ I) ≠ 0 := (aux_sym_4985 a).elim fun y => (b.wz y).imp fun _ n =>
  mul_ne_zero_iff.1 fun z => n (by rw [z, map_zero])
theorem aux_ne_zero_lem_550 (c : a.j 1 = 1 ∧ ∀ γ γ', a.j (γ * γ') = a.j γ * a.π γ (a.j γ')) (γ : a.G) (y : a.Y) : a.ev y (a.j γ) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (by rw [← map_mul, ← c.2 γ γ⁻¹, mul_inv_cancel, c.1, map_one])
theorem aux_eq_lem_10013 (γ : a.G) (f : a.H) (y : a.Y) : a.ev y (a.π γ f) = a.ev (γ⁻¹ • y) f := by rw [← a.aux_sym_2015 γ f, smul_inv_smul]
theorem aux_nonempty_lem_36 (c : a.AuxNs3202 k) : Nonempty (aux_sym_7370 a k) := by
  obtain ⟨Γ, w, r, e, θ, b, -⟩ := c.1
  obtain ⟨S⟩ := aux_lem_20909 b.op.1
  obtain ⟨I, n, n'⟩ := aux_ne_zero_lem_587 b
  choose u hu using S.aux_sym_138 b n
  have o := right_ne_zero_of_mul ((S.aux_eq_lem_2726 (f := θ ∘ I) n fun i => hu (I i)).symm.trans_ne (S.aux_sym_82 n'))
  obtain ⟨D, co⟩ := S.aux_sym_271 c o
  have q : a.j 1 = 1 ∧ ∀ γ γ', a.j (γ * γ') = a.j γ * a.π γ (a.j γ') := ⟨S.inj (mul_right_cancel₀ o (by
    simpa using (S.aux_eq_lem_4934 1 _).symm)), fun γ γ' => S.inj (mul_right_cancel₀ ((map_ne_zero (S.ρ (γ * γ'))).2 o) (by
      rw [← S.aux_eq_lem_4934, map_mul S.ρ, map_mul, ← S.aux_sym_7672, AlgEquiv.mul_apply, mul_assoc, ← map_mul (S.ρ γ), ← S.aux_eq_lem_4934, ← S.aux_eq_lem_4934]
      rfl))⟩
  have s : ∀ γ A w f, a.AuxStruct153 A w f → a.AuxStruct153 (A.map (MulAut.conj γ).toMonoidHom) w (a.j γ ^ w * a.π γ f) := by
    rintro γ A w f h _ ⟨β, m, rfl⟩
    rw [map_mul, map_pow, ← mul_assoc, ← mul_pow, ← q.2, ← AlgEquiv.mul_apply, ← map_mul a.π,
      show (MulAut.conj γ).toMonoidHom β * γ = γ * β from inv_mul_cancel_right _ _, q.2, map_mul a.π, AlgEquiv.mul_apply,
      mul_pow, mul_assoc, ← map_pow, ← map_mul, h β m]
  choose π p using fun γ => aux_sym_111 S.ψ.injective ((S.ρ γ).toRingEquiv.toRingHom.comp S.ψ) fun x => by
    obtain ⟨A, w, f, g, v, e⟩ := (S.mem _).1 ⟨x, rfl⟩
    refine (S.mem _).2 ⟨_, w, _, _, ⟨⟨(a.up A v.1.1).2.2 γ, s γ A w g v.1.2.1, mul_ne_zero (pow_ne_zero _ fun z =>
      (aux_sym_4985 a).elim fun y => aux_ne_zero_lem_550 q γ y (by rw [z, map_zero])) ((map_ne_zero_iff _ (a.π γ).injective).2 v.1.2.2)⟩,
      s γ A w f v.2.1, fun y m => ?_⟩, ?_⟩
    · rw [map_mul, map_mul, map_pow, mul_div_mul_left _ _ (pow_ne_zero _ (aux_ne_zero_lem_550 q γ y)), aux_eq_lem_10013, aux_eq_lem_10013]
      exact v.2.2 _ (a.fld_1493 _ y m)
    · rw [map_mul, map_mul, ← S.aux_sym_7672, ← S.aux_sym_7672, ← e, map_mul, mul_left_comm]
      rfl
  exact ⟨⟨S, c, _, D, co, _, ⟨o, rfl⟩, q, π, p⟩⟩

namespace aux_sym_7370
variable (S : aux_sym_7370 a k)
def aux_decl_179 (y : Fin a.n → S.F) : S.F := (of fun p b => S.D p (y b)).det
def aux_sym_211 (π : S.F →+* S.F) : S.F := S.aux_decl_179 fun b => π (S.t b)
theorem eq_of_ring_hom_lem_212 (π : S.F →+* S.F) (y : Fin a.n → S.F) : S.aux_decl_179 (fun b => π (y b)) = S.aux_sym_211 π * π (S.aux_decl_179 y) :=
  S.co.det (δ := fun p y => S.D p (π y)) (fun p => ⟨by simp [(S.co.aux_sym_1508 p).1], by simp [(S.co.aux_sym_1508 p).2]⟩) π.injective y
theorem eq_of_ring_hom_lem_284 {π : S.F →+* S.F} (h : ∀ b, π (S.t b) = S.t b) : S.aux_sym_211 π = 1 :=
  (congrArg det (Matrix.ext fun p b => by simp [h, S.co.dt, one_apply, eq_comm])).trans det_one
theorem aux_eq_lem_6924 (y : Fin a.n → S.F) : S.aux_sym_165 (fun b => S.ψ (y b)) = S.ω * S.ψ (S.aux_decl_179 y) := S.aux_sym_3848.2 ▸
  S.co.det (δ := fun p y => S.δ p (S.ψ y)) (fun p => ⟨by simp [(S.aux_sym_1508 p).1.1], by simp [(S.aux_sym_1508 p).1.2]⟩) S.ψ.injective y
def aux_sym_3410 (w : ℕ) (x : S.F) (h : a.H) : Prop := S.ι h = S.ψ x * S.ω ^ w
variable {S} {x x' : S.F} {v : κ → S.F}
theorem aux_sym_3410.mul (u : S.aux_sym_3410 w x f) (v : S.aux_sym_3410 w' x' g) : S.aux_sym_3410 (w + w') (x * x') (f * g) := by
  rw [aux_sym_3410, map_mul, map_mul, u, v]; ring
theorem aux_sym_3410.pow (u : S.aux_sym_3410 w x f) (n : ℕ) : S.aux_sym_3410 (w * n) (x ^ n) (f ^ n) := by rw [aux_sym_3410, map_pow, map_pow, u]; ring
theorem aux_sym_3410.aux_sym_60 (u : S.aux_sym_3410 w x f) (v : S.aux_sym_3410 w x' g) : S.aux_sym_3410 w (x - x') (f - g) := by rw [aux_sym_3410, map_sub, map_sub, u, v, sub_mul]
theorem aux_sym_3410.eq (u : S.aux_sym_3410 w x f) (v : S.aux_sym_3410 w x' g) : f = g ↔ x = x' := by
  rw [← S.inj.eq_iff, u, v, mul_left_inj' (pow_ne_zero _ S.aux_sym_3848.1), S.ψ.injective.eq_iff]
theorem aux_sym_3410.z (u : S.aux_sym_3410 w x f) : f = 0 ↔ x = 0 := u.eq (by simp [aux_sym_3410])
theorem alg_hom_complex_eq_of_finset_lem (u : ∀ i, S.aux_sym_3410 w (v i) (θ i)) (s : Finset κ) (c : κ → ℂ) :
    S.ι (∑ i ∈ s, c i • θ i) = (∑ i ∈ s, algebraMap ℂ S.M (c i) * S.ψ (v i)) * S.ω ^ w := by
  rw [map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [S.aux_eq_lem_205, u, mul_assoc]
theorem alg_hom_complex_mem_of_finset_lem (u : ∀ i, S.aux_sym_3410 w (v i) (θ i)) (s : Finset κ) (c : κ → aux_sym_4014) :
    S.aux_sym_3410 w (∑ i ∈ s, c i • v i) (∑ i ∈ s, algebraMap aux_sym_4014 ℂ (c i) • θ i) := (alg_hom_complex_eq_of_finset_lem u s _).trans (by
  simp only [map_sum, S.aux_eq_lem_13089]; rfl)
theorem aeval_eq_of_mvpoly_complex_lem_14 [Finite κ] (u : ∀ i, S.aux_sym_3410 w (v i) (θ i)) {P : MvPolynomial κ ℂ} (p : P.IsHomogeneous j) :
    S.ι (aeval θ P) = aeval (fun i => S.ψ (v i)) P * S.ω ^ (w * j) := by
  rw [S.aeval_eq_of_mvpoly_complex_lem_9, pow_mul, ← aeval_eq_of_mvpoly_lem_43 p]
  exact congrArg (aeval · P) (_root_.funext u)
theorem alg_hom_complex_eq_of_mvpoly_lem_6 (v : κ → S.F) (Q : MvPolynomial κ aux_sym_4014) : aeval (fun i => S.ψ (v i)) (map (algebraMap aux_sym_4014 ℂ) Q) = S.ψ (aeval v Q) :=
  (aeval_map_algebraMap ℂ _ Q).trans (comp_aeval_apply v (IsScalarTower.toAlgHom aux_sym_4014 S.F S.M) Q).symm
theorem aux_sym_3410.aux_sym_120 (u : S.aux_sym_3410 w x f) (γ : a.G) : S.aux_sym_3410 w (S.π γ x * S.aux_sym_211 (S.π γ) ^ w) (a.j γ ^ w * a.π γ f) := by
  have := S.aux_eq_lem_4934 γ fun b => S.ψ (S.t b)
  simp only [← S.fld_2406, S.aux_eq_lem_6924 fun b => S.π γ (S.t b), ← S.aux_sym_3848.2] at this
  rw [aux_sym_3410, map_mul, map_pow, ← S.aux_sym_7672, u, map_mul, map_pow, mul_left_comm, ← mul_pow, ← this, map_mul, map_pow, S.fld_2406, aux_sym_211]
  ring
theorem aux_decl_142 (u : ∀ i, S.aux_sym_3410 w (v i) (θ i)) {s : Finset κ} {c : κ → ℂ} (h : ∑ i ∈ s, c i • θ i = 0) (Λ : ℂ →ₗ[aux_sym_4014] aux_sym_4014) :
    ∑ i ∈ s, Λ (c i) • v i = 0 := by
  obtain ⟨L, l⟩ := S.aux_decl_188 Λ
  simpa only [map_sum, l _ _, map_zero] using congrArg L ((mul_eq_zero_iff_right (pow_ne_zero w S.aux_sym_3848.1)).1
    ((alg_hom_complex_eq_of_finset_lem u s c).symm.trans (by rw [h, map_zero])))
variable (S)
theorem aux_sym_151 [Finite κ] (b : a.AuxStruct50 A w θ) : ∃ v : κ → S.F, (∀ i, S.aux_sym_3410 w (v i) (θ i)) ∧ ∃ E : Finset aux_sym_4014, ∀ π : S.F →+* S.F,
    (∀ c ∈ E, π (algebraMap aux_sym_4014 _ c) = algebraMap aux_sym_4014 _ c) → (∀ i l u, θ l ≠ 0 → S.ψ u * S.ι (θ l) = S.ι (θ i) → π u = u) →
      ∀ i, π (v i) * S.aux_sym_211 π ^ w = v i := by
  obtain ⟨I, n, n'⟩ := aux_ne_zero_lem_587 b
  choose u hu using S.aux_sym_138 b n
  obtain ⟨Q, q, e⟩ := b.aux_sym_7043 I
  have e1 : _ = S.ι (θ (I 0)) ^ _ * _ := S.aux_eq_lem_2726 (f := θ ∘ I) n fun i => hu (I i)
  have e2 := congrArg S.ι e
  rw [S.aeval_eq_of_mvpoly_complex_lem_9, ← _root_.funext hu, aeval_eq_of_mvpoly_lem_43 (q.map _), alg_hom_complex_eq_of_mvpoly_lem_6, map_pow] at e2
  have q0 := left_ne_zero_of_mul (e2.symm.trans_ne (pow_ne_zero _ (S.aux_sym_82 n')))
  rw [e1, S.aux_eq_lem_6924, mul_pow, ← pow_mul, pow_succ, mul_left_comm, mul_right_inj' (pow_ne_zero _ (S.aux_sym_82 n))] at e2
  refine ⟨fun i => u i / aeval u Q * S.aux_decl_179 (fun b => u (I b.succ)) ^ w, fun i => ?_, Q.coeffs, fun π c r i => ?_⟩
  · rw [aux_sym_3410, map_mul, map_pow, mul_assoc, ← mul_pow, mul_comm _ S.ω, e2, map_div₀, ← mul_assoc, div_mul_cancel₀ _ q0, hu]
  have p := fun i => r i _ _ n (hu i)
  rw [map_mul, map_pow, mul_assoc, ← mul_pow, mul_comm (π _) (S.aux_sym_211 π), ← S.eq_of_ring_hom_lem_212, map_div₀, aeval_def, eval₂_eq, map_sum,
    Finset.sum_congr rfl fun d m => by rw [map_mul, c _ (coeff_mem_coeffs d (mem_support_iff.1 m))]]
  simp only [p, map_prod, map_pow]
theorem aux_sym_344 : 0 < k ∧ ∃ Γ ∈ a.Op, ∃ x h, x ≠ 0 ∧ S.aux_sym_3410 k x h ∧ a.AuxStruct153 Γ k h := by
  obtain ⟨Γ, w, r, e, θ, b, rfl⟩ := S.cof.1
  obtain ⟨v, u, -⟩ := S.aux_sym_151 b
  obtain ⟨I, n, -⟩ := aux_ne_zero_lem_587 b
  exact ⟨mul_pos b.op.2 e.succ_pos, Γ, b.op.1, _, _, pow_ne_zero _ (mt (u _).z.2 n), (u _).pow _, aux_sym_7250 (aux_lem_5688 b _) _⟩
theorem aux_sym_158 (o : A ∈ a.Op) (m : a.AuxStruct153 A (k * j) f) : ∃ (l : ℕ) (c : Fin l → ℂ) (x : Fin l → S.F) (h : Fin l → a.H),
    (∀ i, S.aux_sym_3410 (k * j) (x i) (h i)) ∧ f = ∑ i, c i • h i := by
  obtain ⟨-, Γ, o', x, h, x0, r, m'⟩ := S.aux_sym_344
  obtain ⟨B, l, w, n, θ, b⟩ := (S.cof.2 _ ((a.up A o).2.1 Γ o')).1
  obtain ⟨v, u, -⟩ := S.aux_sym_151 b
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 b.op.2
  have m := aux_lem_5041 m (l.trans inf_le_left)
  obtain ⟨P, p, e⟩ := (b.full (k * j) _).1 (mul_comm (k * j) _ ▸ aux_sym_7250 m (w + 1))
  obtain ⟨P', p', e'⟩ := (b.full (k * j) (f * h ^ (w * j))).1 (by
    convert aux_lem_6664 m (aux_sym_7250 (aux_lem_5041 m' (l.trans inf_le_right)) (w * j)) using 1; ring)
  have aux_sym_3848 := S.aux_sym_3848.1
  have := aux_sym_6495 S.aux_decl_188 (G := {x | ∃ h, S.aux_sym_3410 (k * j) x h}) (m := S.ι f / S.ω ^ (k * j)) (N := w + 1) (by
    have x1 := (map_ne_zero S.ψ).2 x0
    have := (congrArg S.ι e').trans (aeval_eq_of_mvpoly_complex_lem_14 u p')
    rw [map_mul, map_pow, r] at this
    rw [show S.ι f / S.ω ^ (k * j) = aeval (fun i => S.ψ (v i)) P' * S.ψ (x ^ (w * j))⁻¹ by
      rw [map_inv₀, map_pow, ← div_eq_mul_inv, div_eq_div_iff (pow_ne_zero _ aux_sym_3848) (pow_ne_zero _ x1)]
      refine mul_right_cancel₀ (pow_ne_zero (k * (w * j)) aux_sym_3848) ?_
      linear_combination this, aeval_def, eval₂_eq, Finset.sum_mul]
    refine sum_mem fun d _ => ?_
    rw [mul_assoc, ← Algebra.smul_def]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨(∏ i ∈ d.support, v i ^ d i) * (x ^ (w * j))⁻¹, by simp⟩) fun Λ L q y z => by
      rw [div_pow, ← map_pow, e, aeval_eq_of_mvpoly_complex_lem_14 u p, ← pow_mul, mul_comm (k * j), mul_div_cancel_right₀ _ (pow_ne_zero _ aux_sym_3848), q.aux_decl_338] at z
      refine IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow w.succ_pos ?_
      rw [mul_pow, ← map_pow, z, ← pow_mul, mul_comm (k * j), ← alg_hom_complex_eq_of_mvpoly_lem_6, ← aeval_eq_of_mvpoly_complex_lem_14 u ((aux_lem_15153 Λ p).map _)]
      exact isIntegral_algebraMap
  obtain ⟨l, c, y, z⟩ := Submodule.mem_span_set'.1 this
  choose x q q' using fun i => (y i).2
  choose h q using q
  refine ⟨l, c, x, h, q, S.inj ?_⟩
  rw [alg_hom_complex_eq_of_finset_lem q, ← div_eq_iff (pow_ne_zero _ aux_sym_3848), ← z]
  simp only [q', Algebra.smul_def]
theorem aux_lem_6962 (o : A ∈ a.Op) (m : a.AuxStruct153 A (k * j) f) : ∃ (l : ℕ) (c : Fin l → ℂ) (x : Fin l → S.F) (h : Fin l → a.H),
    (∀ i, S.aux_sym_3410 (k * j) (x i) (h i) ∧ ∀ γ ∈ A, S.π γ (x i) * S.aux_sym_211 (S.π γ) ^ (k * j) = x i) ∧ f = ∑ i, c i • h i := by
  obtain ⟨l, c, x, h, q, rfl⟩ := S.aux_sym_158 o m
  obtain ⟨l', c', y, z⟩ := Submodule.mem_span_set'.1 (aux_sym_3244 (k := aux_sym_4014) Finset.univ c h)
  choose Λ e using fun i => (y i).2
  refine ⟨l', c', _, _, fun i => ⟨alg_hom_complex_mem_of_finset_lem q Finset.univ fun l => Λ i (c l), fun γ u => (((alg_hom_complex_mem_of_finset_lem q _ _).aux_sym_120 γ).eq
    (alg_hom_complex_mem_of_finset_lem q _ _)).1 (sub_eq_zero.1 ?_)⟩, by simp only [e, z]⟩
  have r := fun l => ((q l).aux_sym_120 γ).aux_sym_60 (q l)
  simpa [smul_sub, Finset.mul_sum, -algebraMap_smul, -IntermediateField.algebraMap_apply] using (alg_hom_complex_mem_of_finset_lem r _ _).z.2
    (aux_decl_142 r (s := Finset.univ) (c := c) (by simpa [smul_sub, Finset.mul_sum, sub_eq_zero] using m γ u) (Λ i))
theorem aux_lem_10948 (x : S.F) : ∃ j b, b ≠ 0 ∧ (∃ h, S.aux_sym_3410 (k * j) b h) ∧ ∃ h, S.aux_sym_3410 (k * j) (x * b) h := by
  obtain ⟨A, w, f, g, u, e⟩ := (S.mem _).1 ⟨x, rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 S.aux_sym_344.1
  obtain ⟨l, c, y, h, q, z⟩ := S.aux_sym_158 u.1.1 (j := w) (mul_comm w _ ▸ aux_sym_7250 u.1.2.1 (k + 1))
  obtain ⟨l', c', y', h', q', z'⟩ := S.aux_sym_158 u.1.1 (j := w) (f := f * g ^ k) (by
    convert aux_lem_6664 u.2.1 (aux_sym_7250 u.1.2.1 k) using 1; ring)
  obtain ⟨Λ, n⟩ := linear_map_alg_hom_ne_zero_of_finset_lem (k := aux_sym_4014) (z.symm.trans_ne (pow_ne_zero _ u.1.2.2))
  obtain ⟨L, p⟩ := S.aux_decl_188 Λ
  refine ⟨w, _, mt (alg_hom_complex_mem_of_finset_lem q _ _).z.2 n, ⟨_, alg_hom_complex_mem_of_finset_lem q _ _⟩, _, (congrArg (S.aux_sym_3410 _ · _) ?_).mp (alg_hom_complex_mem_of_finset_lem q' .univ fun i => Λ (c' i))⟩
  simp only [← p _ _, ← map_sum]
  rw [← smul_eq_mul x, ← map_smul, Algebra.smul_def]
  refine congrArg L (mul_right_cancel₀ (pow_ne_zero ((k + 1) * w) S.aux_sym_3848.1) ?_)
  rw [mul_assoc, ← alg_hom_complex_eq_of_finset_lem q, ← alg_hom_complex_eq_of_finset_lem q', ← z, ← z', map_mul, ← e, pow_succ', map_mul, mul_assoc]
end aux_sym_7370

end aux_sym_6671.aux_sym_67.W
