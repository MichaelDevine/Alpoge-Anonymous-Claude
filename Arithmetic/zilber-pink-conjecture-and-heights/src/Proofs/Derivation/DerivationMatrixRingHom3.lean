import Proofs.Derivation.DerivationMatrixLinearMapDefs
import Proofs.Matrix.MatrixSubgroupFinset

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
namespace aux_sym_6671.aux_sym_7961.DerivationMatrixNs6
open Matrix Filter Topology Complex AuxNs1543
open aux_sym_2962 (AuxStruct76 complexEventuallyNhdsDef_25 aux_decl_659)
open aux_sym_10665 (aux_sym_4497)
open aux_sym_10665.P (aux_sym_9876)
variable {D : AuxStruct54} (K : AuxStruct76 D) (h : aux_sym_10496) {g : aux_sym_5046 D.n ℝ} {f : aux_sym_3583 D.n ℝ → ℂ} {y : aux_sym_3583 D.n ℝ}

theorem aux_lem_24750 (a : aux_sym_4497 D g) : N.AuxNs120 D (g.map ofReal) := ⟨ofRealHom.map_det g ▸ a.1.1.map ofRealHom, fun y => by
  rw [pi_eq_sum_univ' y, mulVec_sum, L.sum_eq_of_finset_lem_161, L.sum_eq_of_finset_lem_161, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg ofRealHom.mapMatrix (a.1.2 (Pi.single i 1))
  rw [map_mul, map_mul] at this
  rw [mulVec_smul, L.aux_sym_8511, L.aux_sym_8511, mul_smul_comm, smul_mul_assoc, show (Pi.single i 1 : aux_sym_3583 D.n ℂ) = aux_sym_135 (Pi.single i 1) from
    funext fun k => by by_cases c : k = i <;> simp [aux_sym_135, c], ← L.eq_of_matrix_lem_759, L.complex_eq_lem_106, L.complex_eq_lem_106]
  exact congrArg _ this⟩
section
include K h
theorem eq_of_complex_lem_977 (a : aux_sym_4497 D g) (f : aux_sym_3583 D.n ℝ → ℂ) (hy : y ∈ D.X) : aux_decl_659 D (g.map ofReal) 0 f y = f (g *ᵥ y) := by
  rw [aux_decl_659, pow_zero, div_one, (h.aux_sym_822 D K _ (aux_lem_24750 a) y hy _ (((h.cn D).2.1 g a).2 y hy)).1]
theorem aux_sym_822 (a : aux_sym_4497 D g) (m : f ∈ D.aux_sym_4913) (hy : y ∈ D.X) : complexEventuallyNhdsDef_25 D (aux_decl_659 D (g.map ofReal) 0 f) y ∧
    ∀ x, K.aux_sym_6987 0 x (aux_decl_659 D (g.map ofReal) 0 f) y = aux_decl_659 D (g.map ofReal) 0 (K.aux_sym_6987 0 (g.map ofReal *ᵥ x) f) y :=
  (h.aux_sym_822 D K _ (aux_lem_24750 a) y hy _ (((h.cn D).2.1 g a).2 y hy)).2.2.2 0 f (aux_sym_5811 h m (a.2 y hy))
theorem aux_mem_lem_2530 (a : aux_sym_4497 D g) (m : f ∈ D.aux_sym_4913) : aux_decl_659 D (g.map ofReal) 0 f ∈ D.aux_sym_4913 := by
  obtain ⟨C, k, b⟩ := m.2
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨(h.it D _).1.2 fun y hy => (aux_sym_822 K h a m hy).1, |C| * (1 + A) ^ k, k, fun y hy => ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [eq_of_complex_lem_977 K h a f hy, mul_assoc, ← mul_pow]
  exact (b _ (a.2 _ hy)).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k)
    (by positivity) (abs_nonneg C))
theorem aux_eq_lem_2174 (a : aux_sym_4497 D g) (F : R D) (p : D.X) : aux_decl_659 D (g.map ofReal) 0 (lift F) p.1 = F.1 ⟨_, a.2 _ p.2⟩ :=
  (eq_of_complex_lem_977 K h a _ p.2).trans (aux_lem_280 F ⟨_, a.2 _ p.2⟩)
end
def aux_decl_220 (a : aux_sym_4497 D g) : R D →ₐ[ℂ] R D where
  toFun F := ⟨fun p => F.1 ⟨_, a.2 _ p.2⟩, (aux_iff_lem_444 D).2 ⟨_, aux_mem_lem_2530 K h a (aux_sym_2630 F), funext (aux_eq_lem_2174 K h a F)⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
def aux_sym_9551 (a : aux_sym_4497 D g) : R D ≃ₐ[ℂ] R D := .ofAlgHom (aux_decl_220 K h a) (aux_decl_220 K h ((h.cn D).2.1 g a).1)
  (AlgHom.ext fun F => aux_eq_lem_15170 fun p => congrArg F.1 (Subtype.ext ((mulVec_mulVec _ _ _).trans (by
    rw [nonsing_inv_mul _ a.1.1, one_mulVec]))))
  (AlgHom.ext fun F => aux_eq_lem_15170 fun p => congrArg F.1 (Subtype.ext ((mulVec_mulVec _ _ _).trans (by
    rw [mul_nonsing_inv _ a.1.1, one_mulVec]))))
theorem eq_of_complex_lem_820 (a : aux_sym_4497 D g) (x : aux_sym_3583 D.n ℂ) (F : R D) : aux_sym_6630 K h x (aux_sym_9551 K h a F) = aux_sym_9551 K h a (aux_sym_6630 K h (g.map ofReal *ᵥ x) F) :=
  aux_eq_lem_15170 fun p => (complex_deriv_eq_lem_59 h x _ (aux_mem_lem_2530 K h a (aux_sym_2630 F)) (aux_eq_lem_2174 K h a F) p).trans ((complex_deriv_lem_99 (aux_mem_lem_2530 K h a (aux_sym_2630 F)) x p.2).symm.trans
    (((aux_sym_822 K h a (aux_sym_2630 F) p.2).2 x).trans (eq_of_complex_lem_977 K h a _ p.2)))
include h in
theorem eq_of_complex_lem_452 (w : Fin K.N → ℂ) (y : aux_sym_3583 D.n ℝ) : W K (K.B *ᵥ w) y = w := congrArg Prod.snd (((h.aux_sym_4658 D K).2.1 (1, K.cd y)).2 w)
def aux_sym_3073 {A : Type} [CommRing A] [Algebra ℂ A] (x : aux_sym_3583 D.n ℂ) (v : Fin K.N → A) : Fin K.N → A :=
  K.A.map (algebraMap ℂ A) *ᵥ ((1 - ad D.L A (K.B.map (algebraMap ℂ A) *ᵥ v) +
    algebraMap ℂ A 2⁻¹ • ad D.L A (K.B.map (algebraMap ℂ A) *ᵥ v) ^ 2) *ᵥ (algebraMap ℂ A ∘ x))
theorem eq_of_alg_hom_complex_lem_4 {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (x : aux_sym_3583 D.n ℂ) (v : Fin K.N → A) (q) :
    φ (aux_sym_3073 K x v q) = aux_sym_3073 K x (φ ∘ v) q := by
  simp only [aux_sym_3073, ad, mulVec, dotProduct, pow_two, mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
    map_apply, one_apply, smul_eq_mul, Function.comp_apply, map_sum, map_mul, map_add, map_sub, AlgHom.commutes, map_intCast,
    apply_ite φ, map_one, map_zero]
variable [IsDomain (R D)]
theorem eq_of_complex_lem_933 (x : aux_sym_3583 D.n ℂ) (q : Fin K.N) (p : D.X) : (aux_sym_6630 K h x (aux_sym_10081 K q)).1 p = W K x p.1 q := by
  have e : aux_sym_4070 K (fun y => K.cd y q) =ᶠ[𝓝 (K.cd p.1)] fun u => u q :=
    mem_of_superset (K.op.1.mem_nhds (aux_mem_lem_1159 p.2)) fun u hu => congrFun (K.bij.1 u hu).2 q
  exact (complex_deriv_eq_lem_59 h x _ (aux_mem_lem_1072 K q) (fun _ => rfl) p).trans (by rw [e.fderiv_eq, (hasFDerivAt_apply q _).fderiv]; rfl)
theorem aux_lem_361 {u v : M D → M D} (π : M D →+* M D) (hu : ∀ a b, u (a * b) = π a * u b + π b * u a)
    (aux_sym_6589 : ∀ a b, v (a * b) = π a * v b + π b * v a) (e : ∀ F, u (ι F) = v (ι F)) (a : M D) : u a = v a := by
  obtain ⟨F, G, n, w⟩ := aux_ne_zero_lem_369 a
  have p := hu a (ι G)
  have q := aux_sym_6589 a (ι G)
  rw [w] at p q
  rw [e, e, q] at p
  exact mul_left_cancel₀ ((map_ne_zero π).2 (aux_ne_zero_lem_883 n)) (add_left_cancel p).symm
theorem pull (a : aux_sym_4497 D g) : ∃ π : M D ≃ₐ[ℂ] M D, ∀ b, (∀ x, auxDef_261 K h x (π b) = π (auxDef_261 K h (g.map ofReal *ᵥ x) b)) ∧
    ∀ y ∈ D.X, (π b ∈ AuxStruct4 D y ↔ b ∈ AuxStruct4 D (g *ᵥ y)) ∧ (π b ∈ AuxStruct4 D y → val y (π b) = val (g *ᵥ y) b) := by
  obtain ⟨π, e⟩ : ∃ π : M D ≃ₐ[ℂ] M D, ∀ F, π (ι F) = ι (aux_sym_9551 K h a F) :=
    ⟨IsFractionRing.algEquivOfAlgEquiv (aux_sym_9551 K h a), IsFractionRing.algEquivOfAlgEquiv_algebraMap _⟩
  refine ⟨π, fun b => ⟨fun x => aux_lem_361 (u := fun b => auxDef_261 K h x (π b)) (v := fun b => π (auxDef_261 K h _ b)) (π : M D →+* M D)
    (fun a b => by rw [map_mul, Derivation.leibniz]; rfl) (fun a b => by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; rfl)
    (fun F => by rw [e, eq_of_complex_lem_776, eq_of_complex_lem_776, e, eq_of_complex_lem_820]) b, fun y hy => ?_⟩⟩
  have r : ∀ F G, aux_sym_96 y (π b) (aux_sym_9551 K h a F) (aux_sym_9551 K h a G) ↔ aux_sym_96 (g *ᵥ y) b F G := fun F G =>
    ⟨fun ⟨_, n, w⟩ => ⟨a.2 y hy, n, π.injective (by rw [map_mul, e, e, w])⟩, fun ⟨_, n, w⟩ => ⟨hy, n, by rw [← e, ← e, ← map_mul, w]⟩⟩
  have r' : π b ∈ AuxStruct4 D y → ∃ F G, aux_sym_96 (g *ᵥ y) b F G := fun m => by
    obtain ⟨F, G, w⟩ := m hy
    obtain ⟨F, rfl⟩ := (aux_sym_9551 K h a).surjective F
    obtain ⟨G, rfl⟩ := (aux_sym_9551 K h a).surjective G
    exact ⟨F, G, (r F G).1 w⟩
  exact ⟨⟨fun m _ => r' m, fun m => let ⟨F, G, w⟩ := m (a.2 y hy); aux_lem_8092 ((r F G).2 w)⟩,
    fun m => let ⟨F, G, w⟩ := r' m; (aux_lem_611 ((r F G).2 w)).trans (aux_lem_611 w).symm⟩
include K h in
theorem aux_sym_7649 (N k : ℕ) (aux_sym_3759 : 0 < N) (aux_sym_5246 : 3 ∣ N) (aux_sym_5270 : 0 < k) (y : aux_sym_3583 D.n ℝ) (hy : y ∈ D.X) (a : M D) (m : a ∈ AuxStruct4 D y)
    (i : ∀ γ ∈ D.aux_sym_5807 N, ∀ x ∈ D.X, a ∈ AuxStruct4 D x → a ∈ AuxStruct4 D (aux_sym_47 γ x) → val (aux_sym_47 γ x) a = val x a) : ∃ j f g, D.AuxStruct153 N (k * j) f ∧
      D.AuxStruct153 N (k * j) g ∧ g y ≠ 0 ∧ ∀ x ∈ D.X, a ∈ AuxStruct4 D x → val x a * g x = f x := by
  obtain ⟨F, G, r⟩ := m hy
  have aux_sym_4746 := aux_ne_zero_lem_664 r.2.1
  have inv : ∀ (γ : D.aux_sym_5807 N) x (hx : x ∈ D.X), lift F (aux_sym_47 γ.1 x) * G.1 ⟨x, hx⟩ = F.1 ⟨x, hx⟩ * lift G (aux_sym_47 γ.1 x) := fun γ x hx => by
    have c := (h.cn D).2.2.1 γ.1 (((L.aux_lem_8125 D N).1 _).1 γ.2).1
    have := mul_right_cancel₀ (mul_ne_zero aux_sym_4746 ((map_ne_zero_iff _ (aux_sym_9551 K h c).injective).2 aux_sym_4746)) (a := aux_sym_9551 K h c F * G)
      (c := F * aux_sym_9551 K h c G) (aux_eq_lem_15170 fun p => by
        show F.1 ⟨_, c.2 _ p.2⟩ * G.1 p * (G.1 p * G.1 ⟨_, c.2 _ p.2⟩) = F.1 p * G.1 ⟨_, c.2 _ p.2⟩ * (G.1 p * G.1 ⟨_, c.2 _ p.2⟩)
        by_cases z : G.1 p * G.1 ⟨_, c.2 _ p.2⟩ = 0
        · rw [z, mul_zero, mul_zero]
        have r₁ : aux_sym_96 p.1 a F G := ⟨p.2, left_ne_zero_of_mul z, r.2.2⟩
        have r₂ : aux_sym_96 (aux_sym_47 γ.1 p.1) a F G := ⟨c.2 _ p.2, right_ne_zero_of_mul z, r.2.2⟩
        exact congrArg (· * _) ((div_eq_div_iff r₂.2.1 r₁.2.1).1 ((aux_lem_611 r₂).symm.trans
          ((i γ.1 γ.2 _ p.2 (aux_lem_8092 r₁) (aux_lem_8092 r₂)).trans (aux_lem_611 r₁)))))
    rw [aux_lem_280 F ⟨aux_sym_47 γ.1 x, c.2 _ hx⟩, aux_lem_280 G ⟨aux_sym_47 γ.1 x, c.2 _ hx⟩]
    exact congrArg (·.1 ⟨x, hx⟩) this
  obtain ⟨u, U, hU, -, aux_sym_6886⟩ := h.aux_sym_6886 D N aux_sym_3759 aux_sym_5246 y hy
  obtain ⟨E, e, -⟩ := aux_sym_6886 _ (aux_sym_2630 F)
  obtain ⟨E', e', t, -⟩ := aux_sym_6886 _ (aux_sym_2630 G)
  obtain ⟨j, ⟨p, -, s⟩, ⟨p', -, s'⟩, n⟩ := ((tendsto_id.const_mul_atTop' aux_sym_5270).eventually (e.and (e'.and
    ((t.tendsto_at (mem_of_mem_nhdsWithin hy hU)).eventually_ne ((aux_lem_280 G ⟨y, hy⟩).trans_ne r.2.1))))).exists
  refine ⟨j, _, _, p, p', left_ne_zero_of_mul n, fun x hx m => ?_⟩
  have c : mk _ p.1 * G = F * mk _ p'.1 := aux_eq_lem_15170 fun q => ((s q.1 q.2).mul_right (G.1 q)).unique ((congrArg (HasSum · _)
    (funext fun γ => (div_mul_eq_mul_div _ _ _).trans ((congrArg (· / _) (inv γ q.1 q.2)).trans (mul_div_assoc _ _ _)))).mpr
      ((s' q.1 q.2).mul_left (F.1 q)))
  obtain ⟨F', G', r'⟩ := m hx
  have := congrArg (aux_sym_10826 D ⟨x, hx⟩) (aux_sym_243 r'.2.2 (F' := mk _ p.1) (G' := mk _ p'.1) (mul_right_cancel₀ (aux_ne_zero_lem_883 aux_sym_4746) (by
    rw [mul_right_comm, r.2.2, ← map_mul, ← map_mul, c])))
  rw [aux_lem_611 r', div_mul_eq_mul_div, div_eq_iff r'.2.1]
  exact this
theorem aux_sym_1508 {a : M D} {F G : R D} (r : aux_sym_96 y a F G) (w : Fin K.N → ℂ) :
    fderiv ℂ (fun u => val (K.pt u) a) (K.cd y) w = val y (auxDef_261 K h (K.B *ᵥ w) a) := by
  have aux_sym_5884 := complex_deriv_lem_46 (K := K) (aux_sym_2630 F) r.1
  have aux_sym_3888 := complex_deriv_lem_46 (K := K) (aux_sym_2630 G) r.1
  have e : ∀ F : R D, aux_sym_4070 K (lift F) (K.cd y) = F.1 ⟨y, r.1⟩ := fun F => (eq_of_complex_lem_425 r.1).trans (aux_lem_280 F ⟨y, r.1⟩)
  have n := (e G).trans_ne r.2.1
  have : (fun u => val (K.pt u) a) =ᶠ[𝓝 (K.cd y)] aux_sym_4070 K (lift F) * (·⁻¹) ∘ aux_sym_4070 K (lift G) := by
    filter_upwards [aux_sym_3888.continuousAt.eventually_ne n, K.op.1.mem_nhds (aux_mem_lem_1159 r.1)] with u z hu
    have l := fun F : R D => aux_lem_280 F ⟨_, (K.bij.1 u hu).1⟩
    exact (aux_lem_611 ⟨(K.bij.1 u hu).1, (l G).symm.trans_ne z, r.2.2⟩).trans (congrArg₂ (· / ·) (l F).symm (l G).symm)
  rw [this.fderiv_eq, (aux_sym_5884.hasFDerivAt.mul ((hasDerivAt_inv n).comp_hasFDerivAt _ aux_sym_3888.hasFDerivAt)).fderiv, aux_lem_611 (of_complex_lem_890 h _ r)]
  simp only [map_sub, map_mul, aux_eq_lem_7399, complex_deriv_eq_lem_7, eq_of_complex_lem_452 K h, ← e F, ← e G, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Function.comp_apply]
  field_simp
  ring
theorem aux_sym_78 (x : aux_sym_3583 D.n ℂ) (a : M D) : auxDef_261 K h x a = ∑ q, auxDef_261 K h x (ι (aux_sym_10081 K q)) * auxDef_261 K h (K.Bᵀ q) a :=
  aux_lem_361 (u := auxDef_261 K h x) (v := fun a => ∑ q, auxDef_261 K h x (ι (aux_sym_10081 K q)) * auxDef_261 K h (K.Bᵀ q) a) (.id _)
    (fun a b => by rw [Derivation.leibniz]; rfl) (fun a b => by
      simp only [Derivation.leibniz, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring) (fun F => by
    simp only [eq_of_complex_lem_776, ← map_mul, ← map_sum]
    refine congrArg _ (aux_eq_lem_15170 fun p => ?_)
    rw [← aux_eq_lem_7399 p (∑ _, _), map_sum, complex_deriv_eq_lem_7, pi_eq_sum_univ' (W K x p.1), map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, aux_eq_lem_7399, aux_eq_lem_7399, eq_of_complex_lem_933, complex_deriv_eq_lem_7, show K.Bᵀ q = K.B *ᵥ Pi.single q 1 from (mulVec_single_one _ q).symm, eq_of_complex_lem_452 K h,
      map_smul, smul_eq_mul]) a
theorem aux_sym_1878 (x : aux_sym_3583 D.n ℂ) (q : Fin K.N) : auxDef_261 K h x (ι (aux_sym_10081 K q)) = aux_sym_3073 K x (fun q => ι (aux_sym_10081 K q)) q := by
  rw [eq_of_complex_lem_776, show aux_sym_6630 K h x (aux_sym_10081 K q) = aux_sym_3073 K x (aux_sym_10081 K) q from aux_eq_lem_15170 fun p => (eq_of_complex_lem_933 K h x q p).trans (Eq.trans (by
    rw [W, AuxStruct54.e2, L.aux_eq_lem_14178, neg_sq, ← sub_eq_add_neg]; rfl) (eq_of_alg_hom_complex_lem_4 K (aux_sym_10826 D p) x (aux_sym_10081 K) q).symm)]
  exact eq_of_alg_hom_complex_lem_4 K (IsScalarTower.toAlgHom ℂ (R D) (M D)) x (aux_sym_10081 K) q
omit [IsDomain (R D)]
theorem aux_lem_22226 (it : aux_sym_2962.auxDef_4442) (aux_sym_4658 : aux_sym_2962.complexDef_624) (aux_sym_822 : aux_sym_2962.aux_sym_7375) (cn : aux_sym_10665.auxDef_10560) (aux_sym_6886 : aux_sym_10665.aux_sym_4958) : aux_sym_7961.AuxNs1543 := fun D K =>
  have h : aux_sym_10496 := ⟨it, aux_sym_4658, aux_sym_822, cn, aux_sym_6886⟩
  have : IsDomain (R D) := AuxNs1543.aux_sym_94 h
  ⟨{ M := M D, O := AuxStruct4 D, val := val, ξ := auxDef_261 K h, v := fun q => ι (aux_sym_10081 K q), aux_sym_1028 := complex_eq_lem_117 h, ch := aux_sym_78 K h
     aux_sym_1878 := fun x => funext fun q => (aux_sym_1878 K h x q).trans (by rw [aux_sym_3073, map_inv₀, map_ofNat])
     hom := fun y hy => ⟨⟨ε hy, fun _ => rfl⟩, aux_eq_lem_11213 hy, aux_ne_zero_lem_744 hy, fun a m => let ⟨_, _, r⟩ := m hy
       ⟨aux_lem_16098 r, fun x => aux_lem_8092 (of_complex_lem_890 h x r), (aux_eq_lem_15152 K r).mono fun _ ⟨_, e, _⟩ => aux_lem_8092 e, aux_lem_727 h K r, aux_eq_zero_lem_5 h K r, aux_sym_1508 K h r⟩⟩
     pull := fun _ => pull K h, aux_sym_10745 := fun f a g b => ne_zero_of_complex_lem_98 f g a b, aux_sym_7649 := aux_sym_7649 K h }⟩
end aux_sym_6671.aux_sym_7961.DerivationMatrixNs6
