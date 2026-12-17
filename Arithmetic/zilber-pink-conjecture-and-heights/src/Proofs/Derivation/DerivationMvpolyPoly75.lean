import Proofs.MvPolynomial.MvpolyPolySubmoduleDefs2
import Proofs.IntermediateField.IntermediateFieldMatrixDet19

set_option autoImplicit false

noncomputable section
namespace aux_sym_6671.aux_sym_3000.aux_sym_3305
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157

abbrev aux_sym_2374 (n : ℕ) (F : Type) [Field F] := Module.Basis (Fin n) F (Derivation ℤ F F)

theorem sum_eq_of_derivation_lem_35 {F : Type} [Field F] {n : ℕ} (c : Fin n → F) (D : Fin n → Derivation ℤ F F) (x : F) :
    (∑ a, c a • D a) x = ∑ a, c a * D a x :=
  (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℤ) (A := F) (M := F)) _ _) x).trans (Finset.sum_apply ..)

theorem alg_hom_eq_of_det_lem_2 {F F' : Type} [Field F] [Field F'] [CharZero F] [Algebra F F'] [Algebra.IsAlgebraic F F'] {n : ℕ}
    (d : aux_sym_2374 n F) (t : Fin n → F) (ht : (of fun a b => d a (t b)).det ≠ 0) :
    ∃ D : aux_sym_2374 n F', ∀ a x, D a (algebraMap F F' x) = algebraMap F F' (d a x) := by
  have : CharZero F' := charZero_of_injective_algebraMap (algebraMap F F').injective
  have ex : ∀ a, ∃ D : Derivation ℤ F' F', ∀ x, D (algebraMap F F' x) = algebraMap F F' (d a x) := fun a => by
    obtain ⟨ψ, hψ⟩ := AuxNs6506.aux_sym_1806.hom (i := algebraMap F F') (δ := fun x => algebraMap F F' (d a x))
      ⟨by simp, fun x y => by simp [mul_comm]⟩
    obtain ⟨D, h1, h2⟩ := AuxNs6506.aux_eq_lem_16258 (algebraMap F F').injective ψ fun x => (hψ x).1
    exact ⟨.mk' (AddMonoidHom.mk' D h1.1).toIntLinearMap fun x y => (h1.2 x y).trans (by simp [mul_comm]),
      fun x => (h2 x).trans (hψ x).2⟩
  choose D hD using ex
  have u : (of fun a b => D a (algebraMap F F' (t b))).det ≠ 0 := by
    simp only [hD]
    exact ((algebraMap F F').map_det _).symm.trans_ne ((map_ne_zero _).2 ht)
  have kill : ∀ δ : Derivation ℤ F' F', (∀ b, δ (algebraMap F F' (t b)) = 0) → δ = 0 := fun δ z => Derivation.ext fun y =>
    AuxNs6506.aux_sym_1806.aux_sym_299 (A := F) (i := RingHom.id F') (δ := δ) ⟨map_add δ, fun a b => by simp [mul_comm]⟩ Function.injective_id
      (fun x => (Module.forall_dual_apply_eq_zero_iff F _).1 fun l => by
        have e := d.sum_repr (l.compDer (δ.compAlgebraMap F))
        have := eq_zero_of_vecMul_eq_zero ht (v := d.repr (l.compDer (δ.compAlgebraMap F))) (funext fun b =>
          ((sum_eq_of_derivation_lem_35 _ _ _).symm.trans (DFunLike.congr_fun e (t b))).trans ((congrArg l (z b)).trans (map_zero l)))
        exact (DFunLike.congr_fun e x).symm.trans (by simp [this])) (Algebra.IsAlgebraic.isAlgebraic y)
  refine ⟨.mk (v := D) (Fintype.linearIndependent_iff.2 fun c e => congrFun (eq_zero_of_vecMul_eq_zero u (funext fun b =>
    (sum_eq_of_derivation_lem_35 _ _ _).symm.trans (DFunLike.congr_fun e (algebraMap F F' (t b)))))) fun δ _ => (Submodule.mem_span_range_iff_exists_fun _).2
      ⟨(fun b => δ (algebraMap F F' (t b))) ᵥ* (of fun a b => D a (algebraMap F F' (t b)))⁻¹, sub_eq_zero.1 (kill _ fun b => ?_)⟩,
    fun a x => by rw [Module.Basis.mk_apply, hD]⟩
  rw [Derivation.sub_apply, sum_eq_of_derivation_lem_35, sub_eq_zero]
  exact congrFun ((vecMul_vecMul _ _ _).trans (by rw [nonsing_inv_mul _ u.isUnit, vecMul_one])) b

theorem det_eq_of_ring_hom_lem {F : Type} [Field F] {n : ℕ} (D : aux_sym_2374 n F) (π : F ≃+* F) :
    ∃ c, ∀ t : Fin n → F, π (of fun a b => D a (t b)).det = c * (of fun a b => D a (π (t b))).det := by
  have ex : ∀ a, ∃ E : Derivation ℤ F F, ∀ x, E (π x) = π (D a x) := fun a =>
    ⟨.mk' (AddMonoidHom.mk' (fun x => π (D a (π.symm x))) (by simp)).toIntLinearMap fun x y => by simp,
      fun x => congrArg (fun y => π (D a y)) (π.symm_apply_apply x)⟩
  choose E hE using ex
  refine ⟨(of fun a r => D.repr (E a) r).det, fun t => (π.map_det _).trans ?_⟩
  rw [← det_mul]
  exact congrArg det (Matrix.ext fun a b => (hE a _).symm.trans ((DFunLike.congr_fun (D.sum_repr (E a)) (π (t b))).symm.trans (sum_eq_of_derivation_lem_35 ..)))

theorem aux_lem_17641 (T : aux_sym_6157) (g : T.G) : ∃ π : T.F ≃+* T.F, ∀ a, T.φ (π a) = T.ext (T.ρ g).toRingEquiv (T.φ a) := by
  have k : ∀ a, ∃ j f f', T.aux_sym_235 j f ∧ T.aux_sym_235 j f' ∧ T.φ a = T.ι f / T.ι f' := fun a => (T.aux_sym_1453 _).1 ⟨a, rfl⟩
  have ex : ∀ a, ∃ b, T.φ b = T.ext (T.ρ g).toRingEquiv (T.φ a) := fun a =>
    let ⟨j, f, f', p, q, e⟩ := k a
    (T.aux_sym_1453 _).2 ⟨j, _, _, aux_lem_8148 p, aux_lem_8148 q, by rw [e, map_div₀, aux_eq_lem_9955, aux_eq_lem_9955]; rfl⟩
  choose π e using ex
  let π' : T.F →+* T.F := ⟨⟨⟨π, T.φ.injective (by simp [e])⟩, fun a b => T.φ.injective (by simp [e])⟩,
    T.φ.injective (by simp [e]), fun a b => T.φ.injective (by simp [e])⟩
  refine ⟨.ofBijective π' ⟨π'.injective, fun a => ?_⟩, e⟩
  obtain ⟨j, f, f', p, q, c⟩ := k a
  obtain ⟨b, t⟩ := (T.aux_sym_1453 _).2 ⟨j, _, _, aux_lem_8148 (g := g⁻¹) p, aux_lem_8148 (g := g⁻¹) q, rfl⟩
  exact ⟨b, T.φ.injective ((e b).trans (by
    rw [t, c, map_div₀, aux_eq_lem_9955, aux_eq_lem_9955]; exact congrArg₂ (T.ι · / T.ι ·) (aux_eq_lem_28 g f) (aux_eq_lem_28 g f')))⟩

theorem of_det_lem_3 (T : aux_sym_6157) (t₀ : Fin T.n → T.F) (n : (of fun a b => T.d a (t₀ b)).det ≠ 0) (k : ∀ g t', (∀ b, T.φ (t' b) =
    T.ext (T.ρ g).toRingEquiv (T.φ (t₀ b))) → T.aux_sym_10069 t' = T.ext (T.ρ g).toRingEquiv (T.aux_sym_10069 t₀)) : T.complexDef_576 := fun g => by
  refine ⟨fun a x => (congrArg (T.ev x) ((T.ρ g).commutes a)).trans ((T.ev x).commutes a), fun j f => aux_lem_8148, fun t t' e => ?_⟩
  obtain ⟨π, p⟩ := aux_lem_17641 T g
  obtain ⟨c, q⟩ := det_eq_of_ring_hom_lem T.d π
  obtain rfl : t' = fun b => π (t b) := funext fun b => T.φ.injective ((e b).trans (p _).symm)
  have := k g _ fun b => p (t₀ b)
  have n' := pow_ne_zero T.k ((map_ne_zero T.φ).2 (right_ne_zero_of_mul ((q t₀).symm.trans_ne ((map_ne_zero π).2 n))))
  simp only [aux_sym_10069, map_mul, map_pow, ← p, q, mul_pow, ← mul_assoc] at this ⊢
  rw [mul_right_cancel₀ n' this]

theorem aux_lem_27178 {R H K : Type} [CommRing R] [CommRing H] [Algebra R H] [Field K] (δ : H →+* K) (U : ValuationSubring K)
    (k : ∀ r, δ (algebraMap R H r) ∈ U) {f : H} (i : IsIntegral R f) : δ f ∈ U := by
  let _ := (δ.comp (algebraMap R H)).toAlgebra
  exact AuxNs462.T.mem_of_alg_hom_lem_6 (i.map_of_comp_eq (RingHom.id R) δ rfl) U k

variable {T : aux_sym_6157} {m : T.aux_sym_6412}

theorem aux_sym_1184 (I : Fin (T.n + 1) → m.κ) : ∃ t : Fin T.n → T.F, ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)) :=
  Classical.skolem.1 fun b => (T.aux_sym_1453 _).2 ⟨1, _, _, m.aux_sym_7014 _, m.aux_sym_7014 _, rfl⟩

theorem det_ne_zero_lem_17 (m : T.aux_sym_6412) : ∃ t : Fin T.n → T.F, (of fun a b => T.d a (t b)).det ≠ 0 := by
  obtain ⟨x⟩ := aux_sym_7695.aux_sym_4985 T
  obtain ⟨I, n, -⟩ := m.aux_sym_8220 x
  refine (aux_sym_1184 I).imp fun t e z => n ?_
  have := m.jac I t e
  rw [aux_sym_10069, z, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, mul_zero, map_eq_zero_iff _ aux_injective_lem_259] at this
  simp [this]

namespace aux_sym_7695
variable (h : aux_sym_7695 m)
abbrev aux_sym_1797 := FractionRing h.aux_sym_8586
abbrev aux_sym_6129 : h.aux_sym_8586 →+* h.aux_sym_1797 := algebraMap _ _
abbrev aux_sym_7644 (j : ℕ) (f : h.aux_sym_8586) : Prop := aux_sym_10576 j (h.aux_sym_10826 · f)

theorem aux_lem_604 {j j' f f'} (a : h.aux_sym_7644 j f) (b : h.aux_sym_7644 j' f') : h.aux_sym_7644 (j + j') (f * f') := fun s x => by
  simp only [map_mul, a s x, b s x]; ring

theorem aux_eq_lem_11194 (f : T.R) (x : T.X) : h.aux_sym_10826 x (algebraMap T.R h.aux_sym_8586 f) = T.ev x f :=
  h.alg_hom_eq_lem_261 f x

theorem alg_hom_lem_210 {j f} (a : T.aux_sym_235 j f) : h.aux_sym_7644 j (algebraMap T.R h.aux_sym_8586 f) := fun s x => by
  simpa only [aux_eq_lem_11194] using a s x

theorem alg_hom_injective_lem_7 : Function.Injective (algebraMap T.R h.aux_sym_8586) :=
  fun _ _ e => FaithfulSMul.algebraMap_injective T.R h.H (congrArg Subtype.val e)

def aux_sym_6220 : Subfield h.aux_sym_1797 where
  carrier := {a | ∃ j f g, h.aux_sym_7644 j f ∧ h.aux_sym_7644 j g ∧ a = h.aux_sym_6129 f / h.aux_sym_6129 g}
  mul_mem' := fun ⟨_, _, _, a, b, e⟩ ⟨_, _, _, a', b', e'⟩ =>
    ⟨_, _, _, h.aux_lem_604 a a', h.aux_lem_604 b b', by rw [e, e', map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨0, 1, 1, fun _ _ => by simp, fun _ _ => by simp, by simp⟩
  zero_mem' := ⟨0, 0, 0, fun _ _ => by simp, fun _ _ => by simp, by simp⟩
  neg_mem' := fun ⟨j, f, g, a, b, e⟩ => ⟨j, -f, g, fun s x => by simpa using a s x, b, by rw [e, map_neg, neg_div]⟩
  inv_mem' := fun _ ⟨j, f, g, a, b, e⟩ => ⟨j, g, f, b, a, by rw [e, inv_div]⟩
  add_mem' := fun ⟨j, f, g, a, b, e⟩ ⟨j', f', g', a', b', e'⟩ => by
    by_cases z : h.aux_sym_6129 g = 0
    · exact ⟨j', f', g', a', b', by rw [e, z, div_zero, zero_add, e']⟩
    by_cases z' : h.aux_sym_6129 g' = 0
    · exact ⟨j, f, g, a, b, by rw [e', z', div_zero, add_zero, e]⟩
    exact ⟨_, f * g' + g * f', _, fun s x => by simp only [map_add, h.aux_lem_604 a b' s x, h.aux_lem_604 b a' s x, mul_add],
      h.aux_lem_604 b b', by rw [e, e', div_add_div _ _ z z', map_add, map_mul, map_mul, map_mul]⟩
def aux_sym_180 : T.Ω →+* h.aux_sym_1797 := IsFractionRing.lift (g := h.aux_sym_6129.comp (algebraMap T.R h.aux_sym_8586)) 
  ((IsFractionRing.injective h.aux_sym_8586 h.aux_sym_1797).comp h.alg_hom_injective_lem_7)

theorem alg_hom_eq_lem_193 (f : T.R) : h.aux_sym_180 (T.ι f) = h.aux_sym_6129 (algebraMap T.R h.aux_sym_8586 f) :=
  IsFractionRing.lift_algebraMap _ f

theorem aux_mem_lem_1796 (a : T.F) : h.aux_sym_180 (T.φ a) ∈ h.aux_sym_6220 :=
  let ⟨j, _, _, p, q, e⟩ := (T.aux_sym_1453 _).1 ⟨a, rfl⟩
  ⟨j, _, _, h.alg_hom_lem_210 p, h.alg_hom_lem_210 q, (congrArg h.aux_sym_180 e).trans ((map_div₀ _ _ _).trans (congrArg₂ _ (h.alg_hom_eq_lem_193 _) (h.alg_hom_eq_lem_193 _)))⟩

instance : Algebra T.F h.aux_sym_6220 := ((h.aux_sym_180.comp T.φ).codRestrict h.aux_sym_6220 h.aux_mem_lem_1796).toAlgebra

theorem aux_sym_4306 : Algebra.IsAlgebraic T.F h.aux_sym_6220 := ⟨fun ⟨_, j, f, g, a, b, rfl⟩ => by
  obtain ⟨γ, g1, g2, -⟩ := h.aux_sym_9676
  obtain ⟨K, _, i, κ, hκ⟩ : ∃ (K : Type) (_ : Field K) (i : h.H →+* K) (κ : h.aux_sym_1797 →+* K), ∀ f, κ (h.aux_sym_6129 f) = i f.1 :=
    ⟨FractionRing h.H, _, algebraMap _ _, IsFractionRing.lift (g := (algebraMap h.H (FractionRing h.H)).comp h.aux_sym_8586.val.toRingHom)
      ((IsFractionRing.injective h.H _).comp Subtype.val_injective), IsFractionRing.lift_algebraMap _⟩
  let _ : Algebra T.F K := (κ.comp (h.aux_sym_180.comp T.φ)).toAlgebra
  have n : i (algebraMap T.R h.H T.ν) ≠ 0 := (hκ (algebraMap T.R _ T.ν)).symm.trans_ne
    ((map_ne_zero κ).2 ((h.alg_hom_eq_lem_193 _).symm.trans_ne ((map_ne_zero _).2 ((map_ne_zero_iff _ aux_injective_lem_259).2 T.aux_sym_5277.1))))
  have k : ∀ f, h.aux_sym_7644 j f → IsIntegral T.F (i f.1 * (i (algebraMap T.R h.H T.ν))⁻¹ ^ j) := fun f a => AuxNs462.T.aux_lem_19363 fun U u => by
    have := aux_lem_27178 ((Polynomial.eval₂RingHom i (i (algebraMap T.R h.H T.ν))⁻¹).comp γ) U (fun r => by
      rw [RingHom.comp_apply, g2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
      refine sum_mem fun l _ => ?_
      obtain ⟨c, e⟩ := (T.aux_sym_1453 _).2 ⟨l, _, _, coeff_lem_24 r l, one_mul l ▸ aux_lem_17953 T.aux_sym_5277.2 l, rfl⟩
      have : κ (h.aux_sym_180 (T.φ c)) ∈ U := u c
      rwa [e, map_div₀, map_div₀, map_pow, map_pow, map_pow, alg_hom_eq_lem_193, alg_hom_eq_lem_193, hκ, hκ, div_eq_mul_inv, ← inv_pow] at this) f.2
    rwa [RingHom.comp_apply, g1 j f.1 a, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial] at this
  refine (isAlgebraic_algHom_iff (⟨κ.comp h.aux_sym_6220.subtype, fun _ => rfl⟩ : h.aux_sym_6220 →ₐ[T.F] K) (κ.comp h.aux_sym_6220.subtype).injective).1 ?_
  show IsAlgebraic T.F (κ (h.aux_sym_6129 f / h.aux_sym_6129 g))
  rw [map_div₀, hκ, hκ, ← mul_div_mul_right _ _ (pow_ne_zero j (inv_ne_zero n)), div_eq_mul_inv]
  exact ((k f a).mul (k g b).inv).isAlgebraic⟩

theorem aux_decl_33 : ∃ D : aux_sym_2374 T.n h.aux_sym_6220, ∀ a x, D a (algebraMap T.F h.aux_sym_6220 x) = algebraMap T.F h.aux_sym_6220 (T.d a x) :=
  have := h.aux_sym_4306
  have := T.φ.charZero
  (det_ne_zero_lem_17 m).elim (alg_hom_eq_of_det_lem_2 T.d)

attribute [local instance] Polynomial.algebra in
theorem aux_sym_175 (f : h.aux_sym_8586) : ∃ (N : ℕ) (g : ℕ → h.aux_sym_8586), (∀ j, h.aux_sym_7644 j (g j)) ∧ f = ∑ j ∈ Finset.range N, g j := by
  obtain ⟨γ, -, g2, aux_sym_8244⟩ := h.aux_sym_9676
  have i := Polynomial.isIntegral_iff_isIntegral_coeff.1 (IsIntegral.map_of_comp_eq (T.aux_sym_9676 : T.R →+* Polynomial T.R) γ
    (RingHom.ext fun r => (g2 r).symm) f.2)
  exact ⟨_, fun j => ⟨_, i j⟩, (aux_sym_8244 f).2.1, Subtype.ext ((aux_sym_8244 f).2.2.trans (map_sum h.aux_sym_8586.val (fun j => ⟨_, i j⟩) _).symm)⟩

theorem aux_sym_294 (s : Set h.aux_sym_8586) (i : LinearIndepOn aux_sym_4014 id s) : LinearIndepOn ℂ (fun f x => h.aux_sym_10826 x f) s :=
  linearIndependent_iff'.2 fun t c e a b => (Module.forall_dual_apply_eq_zero_iff aux_sym_4014 _).1 fun Λ =>
    linearIndependent_iff'.1 i t (fun a => Λ (c a)) (h.aux_decl_142 _ t c Subtype.val (h.inj _ _ fun x => by
      have := congrFun e x
      simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply] at this ⊢
      exact this) Λ) a b

theorem up : ∀ A ∈ h.AuxNs231, (∀ B, A ≤ B → B ∈ h.AuxNs231) ∧ (∀ B ∈ h.AuxNs231, A ⊓ B ∈ h.AuxNs231) ∧
    ∀ g, A.map (MulAut.conj g).toMonoidHom ∈ h.AuxNs231 := fun A ⟨B, b, E, l⟩ => by
  classical
  refine ⟨fun _ l' => ⟨B, b, E, l.trans l'⟩, fun A' ⟨B', b', E', l'⟩ => ⟨_, (T.up B b).2.1 B' b', E ∪ E', fun g a =>
    ⟨l ⟨a.1.1, Subgroup.mem_iInf.2 fun f => Subgroup.mem_iInf.1 a.2 ⟨f, Finset.mem_union_left _ f.2⟩⟩,
      l' ⟨a.1.2, Subgroup.mem_iInf.2 fun f => Subgroup.mem_iInf.1 a.2 ⟨f, Finset.mem_union_right _ f.2⟩⟩⟩⟩,
    fun g => ⟨_, (T.up B b).2.2 g, E.image (g • ·), ?_⟩⟩
  rintro _ ⟨⟨a, c, rfl⟩, k⟩
  refine ⟨a, l ⟨c, Subgroup.mem_iInf.2 fun f => ?_⟩, rfl⟩
  have : (g * a * g⁻¹) • g • f.1 = g • f.1 := Subgroup.mem_iInf.1 k ⟨_, Finset.mem_image_of_mem _ f.2⟩
  rwa [mul_smul, inv_smul_smul, mul_smul, smul_left_cancel_iff] at this

def aux_sym_8248 : aux_sym_6157 where
  X := T.X
  R := h.aux_sym_8586
  ev := h.aux_sym_10826
  aux_sym_8744 := h.aux_sym_175
  ind := h.aux_sym_294
  Ω := h.aux_sym_1797
  F := h.aux_sym_6220
  φ := h.aux_sym_6220.subtype
  aux_sym_1453 a := ⟨fun ⟨b, e⟩ => e ▸ b.2, fun k => ⟨⟨a, k⟩, rfl⟩⟩
  G := T.G
  aux_sym_1126 := T.aux_sym_1126
  ρ := MulSemiringAction.toAlgAut T.G aux_sym_4014 h.aux_sym_8586
  aux_sym_2867 g f x := (h.aux_sym_4673 g f.1 _).trans (congrArg (h.ev · f.1) (inv_smul_smul g x))
  Op := h.AuxNs231
  up := h.up
  aux_sym_10587 f := ⟨_, ⟨m.Γ, m.op.1, {f}, le_rfl⟩, fun g a => Subgroup.mem_iInf.1 a.2 ⟨f, Finset.mem_singleton_self f⟩⟩
  n := T.n
  k := T.k
  kpos := T.kpos
  d := h.aux_decl_33.choose
  ν := algebraMap T.R _ T.ν
  aux_sym_5277 := ⟨(map_ne_zero_iff _ h.alg_hom_injective_lem_7).2 T.aux_sym_5277.1, h.alg_hom_lem_210 T.aux_sym_5277.2⟩
  h := Units.map (algebraMap T.F h.aux_sym_6220).toMonoidHom T.h

theorem det_alg_hom_lem_2 (t : Fin T.n → T.F) : (of fun a b => h.aux_decl_33.choose a (algebraMap T.F h.aux_sym_6220 (t b))).det =
    algebraMap T.F h.aux_sym_6220 (of fun a b => T.d a (t b)).det :=
  (congrArg det (Matrix.ext fun a b => h.aux_decl_33.choose_spec a (t b))).trans ((algebraMap T.F h.aux_sym_6220).map_det _).symm

theorem aux_eq_lem_2417 (t : Fin T.n → T.F) (t' : Fin T.n → h.aux_sym_6220) (e : ∀ b, (t' b).1 = h.aux_sym_180 (T.φ (t b))) : h.aux_sym_8248.aux_sym_10069 t' = h.aux_sym_180 (T.aux_sym_10069 t) := by
  obtain rfl : t' = fun b => algebraMap T.F h.aux_sym_6220 (t b) := funext fun b => Subtype.ext (e b)
  show h.aux_sym_6129 (algebraMap T.R _ T.ν) * (algebraMap T.F h.aux_sym_6220 T.h * (of fun a b => h.aux_decl_33.choose a (algebraMap T.F h.aux_sym_6220 (t b))).det ^ T.k).1 = _
  rw [det_alg_hom_lem_2, ← map_pow, ← map_mul (algebraMap T.F h.aux_sym_6220), aux_sym_10069, map_mul h.aux_sym_180, alg_hom_eq_lem_193]
  rfl

theorem alg_hom_eq_lem_8 (g : T.G) (f : T.R) : g • algebraMap T.R h.aux_sym_8586 f = algebraMap T.R h.aux_sym_8586 (T.ρ g f) :=
  Subtype.ext (h.alg_hom_eq_lem_172 g f)

theorem aux_decl_336 (c : T.complexDef_576) : h.aux_sym_8248.complexDef_576 := by
  obtain ⟨t, n⟩ := det_ne_zero_lem_17 m
  refine of_det_lem_3 h.aux_sym_8248 (fun b => algebraMap T.F h.aux_sym_6220 (t b)) ((h.det_alg_hom_lem_2 t).trans_ne ((map_ne_zero _).2 n)) fun g t' e => ?_
  have k : ∀ a, h.aux_sym_8248.ext (h.aux_sym_8248.ρ g).toRingEquiv (h.aux_sym_180 a) = h.aux_sym_180 (T.ext (T.ρ g).toRingEquiv a) :=
    RingHom.congr_fun (f := (h.aux_sym_8248.ext (h.aux_sym_8248.ρ g).toRingEquiv).toRingHom.comp h.aux_sym_180)
      (g := h.aux_sym_180.comp (T.ext (T.ρ g).toRingEquiv).toRingHom) (IsFractionRing.ringHom_ext (A := T.R) fun f =>
        ((congrArg _ (h.alg_hom_eq_lem_193 f)).trans ((aux_eq_lem_9955 (T := h.aux_sym_8248) _ _).trans (congrArg h.aux_sym_6129 (h.alg_hom_eq_lem_8 g f)))).trans
          ((congrArg h.aux_sym_180 (aux_eq_lem_9955 _ f)).trans (h.alg_hom_eq_lem_193 _)).symm)
  obtain ⟨π, p⟩ := aux_lem_17641 T g
  exact (h.aux_eq_lem_2417 (fun b => π (t b)) t' fun b => (e b).trans ((k _).trans (congrArg h.aux_sym_180 (p _).symm))).trans
    ((congrArg h.aux_sym_180 ((c g).2.2 t _ fun b => p _)).trans ((congrArg _ (h.aux_eq_lem_2417 t _ fun _ => rfl)).trans (k _)).symm)

abbrev r : T.R →ₐ[aux_sym_4014] h.aux_sym_8586 := IsScalarTower.toAlgHom aux_sym_4014 T.R h.aux_sym_8586

theorem aux_sym_8220 (x : T.X) (t₀ : T.R) (t : Fin T.n → T.R) (k : ∃! τ, T.aux_decl_553 x t₀ t τ) :
    ∃! τ, h.aux_sym_8248.aux_decl_553 x (h.r t₀) (fun b => h.r (t b)) τ := by
  obtain ⟨τ, ⟨a, b, c⟩, u⟩ := k
  let _ := τ.toRingHom.toAlgebra
  have : FaithfulSMul T.R h.aux_sym_8586 := (faithfulSMul_iff_algebraMap_injective ..).2 h.alg_hom_injective_lem_7
  obtain ⟨ψ, p, q⟩ := alg_hom_eq_of_poly_aeval_lem_2 (σ := Fin T.n) (fun f => (a f).trans (h.aux_eq_lem_11194 f x).symm) (h.aux_decl_367 x)
  refine ⟨⟨ψ.toRingHom, fun s => (ψ.commutes (algebraMap aux_sym_4014 T.R s)).symm.symm.trans (τ.commutes s) ▸ congrArg ψ (h.r.commutes s).symm⟩,
    ⟨p, (ψ.commutes _).trans (b.trans (congrArg _ (h.aux_eq_lem_11194 _ x).symm)), fun l => (ψ.commutes _).trans
      ((c l).trans (congrArg (MvPowerSeries.C · + _) (h.aux_eq_lem_11194 _ x).symm))⟩, fun χ ⟨a', b', c'⟩ => AlgHom.ext fun f => ?_⟩
  exact AlgHom.congr_fun (q ⟨χ.toRingHom, AlgHom.congr_fun (u (χ.comp h.r) ⟨fun f => (a' _).trans (h.aux_eq_lem_11194 f x),
    b'.trans (congrArg _ (h.aux_eq_lem_11194 _ x)), fun l => (c' l).trans (congrArg (MvPowerSeries.C · + _) (h.aux_eq_lem_11194 _ x))⟩)⟩ a') f

theorem iff_of_subgroup_lem_2 {A : Subgroup T.G} {f : T.R} : h.r f ∈ h.aux_sym_8248.aux_sym_35 A ↔ f ∈ T.aux_sym_35 A :=
  forall₂_congr fun g _ => (Eq.congr_left (h.alg_hom_eq_lem_8 g f)).trans h.alg_hom_injective_lem_7.eq_iff

def aux_sym_5355 : h.aux_sym_8248.aux_sym_6412 where
  κ := m.κ
  z i := h.r (m.z i)
  aux_sym_7014 i := h.alg_hom_lem_210 (m.aux_sym_7014 i)
  Γ := m.Γ
  op := ⟨⟨_, m.op.1, ∅, inf_le_left⟩, fun _ => h.aux_sym_204⟩
  full f := by
    have e : Algebra.adjoin aux_sym_4014 (Set.range fun i => h.r (m.z i)) = (Algebra.adjoin aux_sym_4014 (Set.range m.z)).map h.r := by
      rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl
    exact ⟨fun k => (h.aux_sym_3414 fun g => k g.1 g.2).elim fun a t => e.ge ⟨a, (m.full a).1 (h.iff_of_subgroup_lem_2.1
      (t.symm.subst (motive := (· ∈ h.aux_sym_8248.aux_sym_35 m.Γ)) k)), t⟩, fun k => (e.le k).elim fun a t =>
        t.2.subst (motive := (· ∈ h.aux_sym_8248.aux_sym_35 m.Γ)) (h.iff_of_subgroup_lem_2.2 ((m.full a).2 t.1))⟩
  free := m.free
  sep A o l x x' k := by
    obtain ⟨g, a, rfl⟩ := m.sep _ m.op.1 le_rfl x x' fun f c =>
      (h.aux_eq_lem_11194 f x').symm.trans ((k _ (h.iff_of_subgroup_lem_2.2 fun g b => c g (l b))).trans (h.aux_eq_lem_11194 f x))
    exact ⟨g, h.aux_decl_321 o l a x k, rfl⟩
  e := m.e
  χ := m.χ
  aux_sym_9719 := m.aux_sym_9719
  aux_sym_8060 w := (exists_congr fun x => Eq.congr_right (funext fun i => h.aux_eq_lem_11194 _ x)).trans ((m.aux_sym_8060 w).trans (and_congr_right'
    (forall_congr' fun P => imp_congr_left ((map_eq_zero_iff h.r h.alg_hom_injective_lem_7).symm.trans
      (Eq.congr_left (MvPolynomial.comp_aeval_apply _ _ _))))))
  J I := h.r (m.J I)
  jac I t' e := by
    obtain ⟨t, k⟩ := aux_sym_1184 (m := m) I
    have := congrArg h.aux_sym_180 (m.jac I t k)
    rw [map_mul, map_pow, alg_hom_eq_lem_193, alg_hom_eq_lem_193, ← h.aux_eq_lem_2417 t t' fun b => (e b).trans (by rw [k, map_div₀, alg_hom_eq_lem_193, alg_hom_eq_lem_193]; rfl)] at this
    exact this
  aux_sym_4195 I := h.iff_of_subgroup_lem_2.2 (m.aux_sym_4195 I)
  aux_sym_8220 x := (m.aux_sym_8220 x).imp fun I k => ⟨((congrArg (h.aux_sym_10826 x) (map_mul h.r _ _).symm).trans (h.aux_eq_lem_11194 _ x)).trans_ne k.1, h.aux_sym_8220 x _ _ k.2⟩
def ext : Ext m h.aux_sym_5355 where
  x := .refl _
  g := .refl _
  r := h.r
  κ := .refl _
  n := rfl
  act y := ⟨fun _ => rfl, fun _ => rfl, (h.aux_eq_lem_11194 · y)⟩
  aux_sym_5355 := ⟨fun _ => rfl, fun _ => Iff.rfl, fun c => (congrArg (· ∈ m.χ) Finsupp.mapDomain_id).symm.to_iff, fun _ => rfl⟩

end aux_sym_7695
end aux_sym_6671.aux_sym_3000.aux_sym_3305
