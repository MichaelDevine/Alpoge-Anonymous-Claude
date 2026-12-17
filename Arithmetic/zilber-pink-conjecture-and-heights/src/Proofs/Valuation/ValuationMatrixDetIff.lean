import Proofs.Valuation.ValuationPadicMatrix
import Proofs.Padic.PadicMatrixZmodIff
import Proofs.Matrix.MatrixFinsetCard14
import Proofs.Matrix.MatrixTraceLinearMap7

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix AuxStruct54
section
variable {n l : ℕ} {H : aux_sym_7836.AuxNs4060 n l} {Λ : aux_sym_5566.AuxStruct24 l} {μ : Fin l → ℤ} {R : Type} [CommRing R] {g g' : aux_sym_5046 n R}
theorem aux_iff_lem_1697 : AuxNs6441 H μ g ↔ g.BlockTriangular fun i => OrderDual.toDual (H.wt i ⬝ᵥ μ) := ⟨fun h i j a => h i j a, fun h _ _ a => h a⟩
theorem AuxNs6441.mul (h : AuxNs6441 H μ g) (h' : AuxNs6441 H μ g') : AuxNs6441 H μ (g * g') := aux_iff_lem_1697.2 ((aux_iff_lem_1697.1 h).mul (aux_iff_lem_1697.1 h'))
theorem AuxNs6441.aux_decl_130 (h : AuxNs6441 H μ g) (u : IsUnit g) : AuxNs6441 H μ g⁻¹ :=
  haveI := u.invertible
  aux_iff_lem_1697.2 (blockTriangular_inv_of_blockTriangular (aux_iff_lem_1697.1 h))
theorem AuxNs6441.map {R' : Type} [CommRing R'] (h : AuxNs6441 H μ g) (f : R →+* R') : AuxNs6441 H μ (g.map f) := fun i j a =>
  (congrArg f (h i j a)).trans (map_zero f)
theorem aux_lem_13553 (u : IsUnit g) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 :=
  ⟨mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 u), nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u)⟩
theorem map_inv' {R' : Type} [CommRing R'] (u : IsUnit g) (f : R →+* R') : g⁻¹.map f = (g.map f)⁻¹ :=
  (inv_eq_right_inv (by rw [← Matrix.map_mul, (aux_lem_13553 u).1, Matrix.map_one _ (map_zero f) (map_one f)])).symm
variable (H μ) in
def aux_sym_8988 (g g' : aux_sym_5046 n R) : Prop := IsUnit g ∧ ∃ k, IsUnit k ∧ AuxNs6441 H μ k ∧ g' = g * k
theorem aux_sym_8988.u (h : aux_sym_8988 H μ g g') : IsUnit g' := let ⟨a, _, b, _, e⟩ := h; e ▸ a.mul b
theorem aux_sym_8988.symm (h : aux_sym_8988 H μ g g') : aux_sym_8988 H μ g' g := let ⟨_, k, b, c, e⟩ := h
  ⟨h.u, k⁻¹, isUnit_nonsing_inv_iff.2 b, c.aux_decl_130 b, by rw [e, Matrix.mul_assoc, (aux_lem_13553 b).1, Matrix.mul_one]⟩
theorem aux_sym_8988.trans {g''} (h : aux_sym_8988 H μ g g') (h' : aux_sym_8988 H μ g' g'') : aux_sym_8988 H μ g g'' :=
  let ⟨a, k, b, c, e⟩ := h
  let ⟨_, k', b', c', e'⟩ := h'
  ⟨a, k * k', b.mul b', c.mul c', by rw [e', e, Matrix.mul_assoc]⟩
theorem aux_sym_8988.aux_decl_157 (u : IsUnit g) (u' : IsUnit g') (h : AuxNs6441 H μ (g⁻¹ * g')) : aux_sym_8988 H μ g g' :=
  ⟨u, _, (isUnit_nonsing_inv_iff.2 u).mul u', h, by rw [← Matrix.mul_assoc, (aux_lem_13553 u).1, Matrix.one_mul]⟩
theorem aux_sym_8988.f (h : aux_sym_8988 H μ g g') : AuxNs6441 H μ (g⁻¹ * g') := by
  obtain ⟨a, k, -, c, rfl⟩ := h
  rwa [← Matrix.mul_assoc, (aux_lem_13553 a).2, Matrix.one_mul]
theorem aux_sym_8988.left {a} (h : aux_sym_8988 H μ g g') (u : IsUnit a) : aux_sym_8988 H μ (a * g) (a * g') :=
  let ⟨b, k, c, d, e⟩ := h
  ⟨u.mul b, k, c, d, by rw [e, Matrix.mul_assoc]⟩
theorem aux_sym_8988.map {R' : Type} [CommRing R'] (h : aux_sym_8988 H μ g g') (f : R →+* R') : aux_sym_8988 H μ (g.map f) (g'.map f) :=
  let ⟨b, k, c, d, e⟩ := h
  ⟨b.map f.mapMatrix, k.map f, c.map f.mapMatrix, d.map f, by rw [e, Matrix.map_mul]⟩
theorem aux_lem_29620 {R' : Type} [CommRing R'] {Lt : MatrixSumStruct n} (h : L.aux_sym_10576 Lt g) (f : R →+* R') : L.aux_sym_10576 Lt (g.map f) := fun y => by
  have e : ∀ x, (ad Lt R x).map f = ad Lt R' (f ∘ x) := fun x => Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
  rw [pi_eq_sum_univ' y, mulVec_sum, L.sum_eq_of_finset_lem_161, L.sum_eq_of_finset_lem_161, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg (·.map f) (h (Pi.single i 1))
  have s : f ∘ Pi.single i 1 = Pi.single i 1 := funext fun j => by simp [Pi.single_apply, apply_ite f]
  simp only [Matrix.map_mul, e, show f ∘ (g *ᵥ Pi.single i 1) = g.map f *ᵥ f ∘ Pi.single i 1 from
    funext (RingHom.map_mulVec f g _), s] at this
  rw [mulVec_smul, L.aux_sym_8511, L.aux_sym_8511, mul_smul_comm, smul_mul_assoc, this]
theorem of_subring_lem_10 (σ : aux_sym_5566.Std H) {F : Type} [Field F] [CharZero F] {A : Subring F} {g : aux_sym_5046 n F} (h : g ∈ aux_sym_5566.G H Λ A) : IsUnit g :=
  IsUnit.of_mul_eq_one _ (aux_lem_26682 σ h).2.1
theorem of_ring_hom_lem_41 {R' : Type} [CommRing R'] (φ : R →+* R') (h : g ∈ aux_sym_5566.T H ⊤) : g.map φ ∈ aux_sym_5566.T H ⊤ :=
  (aux_sym_5566.aux_sym_10381 fun ν u _ _ => Submonoid.mem_comap.2 ((aux_sym_5566.aux_sym_10593 φ ν u).symm ▸ aux_sym_5566.aux_mem_lem_1549 ν trivial trivial) :
    aux_sym_5566.T H ⊤ ≤ (aux_sym_5566.T H ⊤).comap φ.mapMatrix) h
theorem of_ring_hom_complex_lem_46 (σ : aux_sym_5566.Std H) {w t : aux_sym_5046 n ℂ} (hw : w ∈ aux_sym_5566.N H Λ ⊤) (ht : t ∈ aux_sym_5566.T H ⊤) (τ : ℂ →+* ℂ) : aux_sym_8988 H μ w (t * w.map τ) := by
  obtain ⟨c, hc⟩ := aux_sym_5566.aux_sym_10.aux_lem_11270 σ
  obtain ⟨-, ω, m, -⟩ := (hc c le_rfl ℂ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit).aux_mem_lem_177 hw
  have u := of_subring_lem_10 σ hw.1
  refine .aux_decl_157 u ((of_subring_lem_10 σ (Λ := Λ) (aux_sym_5566.aux_lem_7219 ht)).mul (u.map τ.mapMatrix)) fun i j a => ?_
  exact aux_sym_5566.aux_sym_10.aux_sym_87.aux_sym_76 (w := ω) ((aux_sym_5566.aux_sym_10.aux_lem_4425 ht).mul fun a b f => (congrArg τ (m a b f)).trans (map_zero τ)) (m.aux_decl_130 (aux_lem_13553 u).1) i j
    fun e => by rw [sub_eq_zero.1 e] at a; exact a.false
theorem aux_lem_24209 {Z : aux_sym_3583 n ℂ} (h : AuxNs1402 H μ Λ Z) : IsUnit (ex H Z) := by
  have h1 : ∀ i j, ad H.L ℂ Z i j ≠ 0 → H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ := fun i j e => by
    rw [ad, Matrix.sum_apply] at e
    obtain ⟨k, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
    rw [H.aux_sym_8744 k j i fun z => e (by simp [z]), add_dotProduct, (h k (left_ne_zero_of_mul e)).1]
    omega
  have h2 : ∀ i j, H.wt j ⬝ᵥ μ ≤ H.wt i ⬝ᵥ μ → ex H Z i j = (1 : aux_sym_5046 n ℂ) i j := fun i j e => by
    have a : ad H.L ℂ Z i j = 0 := by_contra fun z => (h1 i j z).not_ge e
    have b : (ad H.L ℂ Z ^ 2) i j = 0 := by
      rw [sq, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by_contra fun z =>
        ((h1 _ _ (left_ne_zero_of_mul z)).trans (h1 _ _ (right_ne_zero_of_mul z))).not_ge e
    simp [ex, a, b]
  have h3 : (ex H Z).BlockTriangular fun i => H.wt i ⬝ᵥ μ := fun i j a =>
    (h2 i j a.le).trans (one_apply_ne fun e => by rw [e] at a; exact a.false)
  rw [isUnit_iff_isUnit_det, h3.det, Finset.prod_eq_one fun a _ => ?_]
  · exact isUnit_one
  rw [show (ex H Z).toSquareBlock _ a = 1 from Matrix.ext fun i j => (h2 _ _ (j.2.trans i.2.symm).le).trans (by
    simp [Matrix.one_apply, Subtype.ext_iff]), det_one]
end
section
variable {p : ℕ} {e : Loc p} {Λ : aux_sym_5566.AuxStruct24 e.l} {b h h' : aux_sym_5046 e.s.N e.K}
theorem ring_hom_mem_lem_5 (k : ℕ) : ∀ a ∈ e.W.toSubring, (e.σ ^ k : e.K ≃+* e.K).toRingHom a ∈ e.W.toSubring := by
  induction k with
  | zero => exact fun _ h => h
  | succ k ih => exact fun a h => pow_succ e.σ k ▸ ih _ (e.ringHomDef_149 ⟨a, h⟩).2
theorem aux_mem_lem_97 : ∀ a ∈ e.W.toSubring, e.σ.symm.toRingHom a ∈ e.W.toSubring := fun a h => (e.aux_sym_3482 _).2 (by
  refine ((e.v.fr _).1.symm.trans (congrArg e.v.ν (e.hK.1 (e.σ.symm a)).symm)).trans_le ?_
  rw [e.σ.apply_symm_apply]
  exact (e.aux_sym_3482 _).1 h)
theorem aux_eq_lem_16576 : (e.H.aux_sym_9569 e.μ e.ϖ).map e.σ = e.H.aux_sym_9569 e.μ e.ϖ := (aux_sym_5566.aux_sym_10593 e.σ.toRingHom e.μ e.ϖ).trans
  (congrArg _ (Units.ext (show e.σ e.ϖ.1 = e.ϖ.1 by rw [e.hϖ, map_natCast])))
theorem aux_lem_13175 (hb : b ∈ aux_sym_5566.G e.H Λ ⊤) (σb : b.map e.σ = b) (x : e.aux_sym_7894 Λ e.μ b h) (N : ℕ) : e.aux_sym_7894 Λ e.μ b (e.aux_sym_6220 b N h) := by
  induction N with
  | zero => exact x
  | succ N ih =>
    obtain ⟨a, k, c, k', c', d⟩ := ih
    have m := fun {g} => mem_of_ring_hom_lem_11 (H := e.H) (Λ := Λ) (g := g) two_ne_zero.isUnit (e.σ ^ 1 : e.K ≃+* e.K).toRingHom (ring_hom_mem_lem_5 1)
    rw [pow_one] at m
    refine ⟨mul_mem hb (mem_of_ring_hom_lem_11 two_ne_zero.isUnit e.σ.toRingHom (fun _ _ => Subring.mem_top _) a), _, m c, _, m c', ?_⟩
    have := congrArg (·.map e.σ) d
    simp only [Matrix.map_mul, σb, aux_eq_lem_16576] at this
    rw [Loc.aux_sym_6220, Matrix.mul_inv_rev, Matrix.mul_assoc _ b⁻¹, (aux_lem_26682 e.hH.1 hb).2.2, Matrix.mul_one, Matrix.map_mul, σb,
      ← Matrix.mul_assoc]
    exact (map_inv' (of_subring_lem_10 e.hH.1 a) e.σ.toRingHom ▸ this :)
theorem aux_eq_lem_4860 (x : e.aux_sym_7894 Λ e.μ b h) : ∃ h' ∈ aux_sym_5566.G e.H Λ ⊤, e.AuxNs4741 h h' ∧
    ∃ k ∈ aux_sym_5566.G e.H Λ e.W.toSubring, h'⁻¹ * b * h'.map e.σ = k * e.H.aux_sym_9569 e.μ e.ϖ := by
  obtain ⟨a, k, c, k', c', d⟩ := x
  have m := mem_of_ring_hom_lem_11 two_ne_zero.isUnit e.σ.symm.toRingHom aux_mem_lem_97 (aux_lem_26682 e.hH.1 c').1
  refine ⟨_, mul_mem a (aux_lem_22657 le_rfl le_top m), ⟨_, aux_lem_22657 le_top le_rfl m, rfl⟩, _, mul_mem (aux_lem_26682 e.hH.1 m).1 c, ?_⟩
  rw [Matrix.map_mul, show (k'⁻¹.map e.σ.symm.toRingHom).map e.σ = k'⁻¹ from Matrix.ext fun _ _ => e.σ.apply_symm_apply _,
    Matrix.mul_inv_rev, Matrix.mul_assoc _ h⁻¹, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ k'⁻¹, d, Matrix.mul_assoc _ k',
    (aux_lem_26682 e.hH.1 c').2.1, Matrix.mul_one, Matrix.mul_assoc]
theorem Loc.AuxNs4741.symm (x : e.AuxNs4741 h h') : e.AuxNs4741 h' h := let ⟨k, a, b⟩ := x
  ⟨k⁻¹, (aux_lem_26682 e.hH.1 a).1, by rw [b, Matrix.mul_assoc, (aux_lem_26682 e.hH.1 a).2.1, Matrix.mul_one]⟩
theorem Loc.AuxNs4741.trans {h''} (x : e.AuxNs4741 h h') (y : e.AuxNs4741 h' h'') : e.AuxNs4741 h h'' :=
  let ⟨k, a, b⟩ := x
  let ⟨k', a', b'⟩ := y
  ⟨k * k', mul_mem a a', by rw [b', b, Matrix.mul_assoc]⟩
theorem Loc.AuxNs4741.aux_decl_214 {f : ℕ} (x : e.AuxNs4741 h (h.map (e.σ ^ f : e.K ≃+* e.K))) (i : ℕ) :
    e.AuxNs4741 h (h.map (e.σ ^ (f * i) : e.K ≃+* e.K)) := by
  induction i with
  | zero => exact ⟨1, one_mem _, (Matrix.mul_one h).symm⟩
  | succ i ih =>
    obtain ⟨k, a, b⟩ := x
    refine ih.trans ⟨_, mem_of_ring_hom_lem_11 two_ne_zero.isUnit _ (ring_hom_mem_lem_5 (f * i)) a, ?_⟩
    rw [Nat.mul_succ, pow_add]
    exact (congrArg (·.map (e.σ ^ (f * i) : e.K ≃+* e.K)) b).trans Matrix.map_mul
theorem ring_hom_complex_mem_lem {ϱ : aux_sym_5046 e.s.N ℂ} (u : IsUnit ϱ) {τ : ℂ ≃+* ℂ} (x : ϱ⁻¹ * ϱ.map τ ∈ aux_sym_5566.T e.H ⊤) (i : ℕ) :
    ϱ⁻¹ * ϱ.map (τ ^ i : ℂ ≃+* ℂ) ∈ aux_sym_5566.T e.H ⊤ := by
  induction i with
  | zero => exact (show ϱ⁻¹ * ϱ = 1 from (aux_lem_13553 u).2).symm ▸ one_mem _
  | succ i ih =>
    have := mul_mem x (of_ring_hom_lem_41 τ.toRingHom ih)
    rw [Matrix.map_mul, map_inv' u, Matrix.mul_assoc, ← Matrix.mul_assoc (ϱ.map τ),
      show ϱ.map τ * (ϱ.map τ.toRingHom)⁻¹ = 1 from (aux_lem_13553 (u.map τ.toRingHom.mapMatrix)).1, Matrix.one_mul] at this
    rw [pow_succ']
    exact this
theorem aux_lem_9518 {ϱ : aux_sym_5046 e.s.N ℂ} (u : IsUnit ϱ) {j : aux_sym_5046 e.s.N e.K} (t : e.AuxNs742 ϱ j) (s : e.S ((j - 1) ^ e.s.N)) (i) :
    e.v.ν ((ϱ⁻¹ * e.C j * ϱ) i i - 1) < 1 := by
  obtain ⟨d, hd⟩ := aux_sym_5566.aux_eq_lem_6182 t.2
  let f := (aux_sym_4629 (aux_lem_13553 u).2 (aux_lem_13553 u).1).comp e.K.subtype.mapMatrix
  have h1 : e.C ((j - 1) ^ e.s.N) * ϱ = ϱ * diagonal ((d - 1) ^ e.s.N) := by
    rw [← diagonal_pow, show diagonal (d - 1) = diagonal d - 1 from (diagonal_sub d 1).symm, ← hd,
      show ϱ⁻¹ * e.C j * ϱ = f j from rfl, ← map_one f, ← map_sub, ← map_pow, show f _ = ϱ⁻¹ * e.C _ * ϱ from rfl,
      Matrix.mul_assoc, ← Matrix.mul_assoc, (aux_lem_13553 u).1, Matrix.one_mul]
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => e.w.V.valuation (ϱ k i)) ⟨i, Finset.mem_univ i⟩
  obtain ⟨k', h0⟩ := aux_sym_5566.aux_sym_10.aux_ne_zero_lem_562 (aux_lem_13553 u).1 i
  have h2 : 0 < e.w.V.valuation (ϱ k i) := ((Valuation.pos_iff _).2 h0).trans_le (hk k' (Finset.mem_univ _))
  have h3 : e.w.V.valuation ((e.C ((j - 1) ^ e.s.N) * ϱ) k i) < e.w.V.valuation (ϱ k i) := by
    rw [Matrix.mul_apply]
    refine Valuation.map_sum_lt _ h2.ne' fun l _ => ?_
    exact (e.w.V.valuation.map_mul _ _).trans_lt
      ((mul_le_mul_right (hk l (Finset.mem_univ _)) _).trans_lt (mul_lt_of_lt_one_left h2 (e.aux_sym_117.2 (s k l))))
  rw [h1, mul_diagonal, map_mul, mul_lt_iff_lt_one_right h2, Pi.pow_apply, map_pow] at h3
  rw [hd, diagonal_apply_eq]
  exact e.aux_sym_117.1 (not_le.1 fun a => h3.not_ge (one_le_pow₀ a))
end
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D C p}
theorem aux_sym_6738.aux_sym_53 {P : aux_sym_3628 e} {c x h} (a : aux_sym_6738 P c x h) (g) : aux_sym_6738 (P.aux_sym_53 g) c x (e.C g * h) := by
  obtain ⟨a1, a2, Q, ⟨d, c, α, hk, e1, e2, aux_sym_7858⟩, k, E₀, on, aux_sym_755⟩ := a
  exact ⟨a1, a2, Q.aux_sym_53 g, ⟨d, c, α, hk, e1, e2, (Matrix.mul_assoc _ _ _).trans (congrArg _ aux_sym_7858)⟩, k, E₀, on,
    (congrArg _ aux_sym_755).trans (Matrix.mul_assoc _ _ _).symm⟩
theorem Eq.rfl' (P : aux_sym_3628 e) : Eq P P := ⟨1, Nat.coprime_one_left p, 1, aux_lem_5485, (aux_lem_7875 _).symm, by rw [aux_eq_lem_7028, Matrix.one_mul],
  by rw [aux_eq_lem_8533, Matrix.mul_one]⟩
theorem aux_lem_27051 {P : aux_sym_3628 e} {c x h} (a : aux_sym_6738 P c x h) : aux_sym_8668 (e.v.σ ^ 0) P P := by
  obtain ⟨i, hy, -⟩ := a.2.1.1
  refine ⟨c, x, x, h, a, a, fun _ => rfl, P.y, fun _ => 1, 1, P.E, (C.one _ hy _ _).2 ⟨1, one_mem _, by simp [aux_sym_47],
    fun _ _ i j => by simp⟩, fun M _ _ => aux_sym_2605.2 fun q => ?_, (Matrix.one_mul P.a).symm ▸ Eq.rfl' P⟩
  rw [show AuxNs6498.aux_sym_3395 (1 : aux_sym_5046 D.n ℤ) = 1 from K.aux_sym_1308, aux_eq_lem_7028]
  exact aux_lem_8454 (norm_nonneg _)

omit [Fact p.Prime] in
theorem pass (good : auxDef_1748) (grp : auxDef_14198) (red : auxDef_12687) (aux_sym_847 : auxDef_996) (aux_sym_2177 : ringHomDef_156) (aux_sym_8326 : auxDef_11107) (aux_sym_4405 : auxDef_11336) (aux_sym_9205 : auxDef_8778) : auxDef_9234 :=
    fun D C g aux_sym_10991 => by
  obtain ⟨cG, hG, good⟩ := good g.toAuxStruct242
  obtain ⟨c1, -, grp⟩ := grp D C g aux_sym_10991
  obtain ⟨c2, -, red⟩ := red D C g aux_sym_10991
  obtain ⟨aux_sym_10146, -, aux_sym_847⟩ := aux_sym_847 D C g aux_sym_10991
  obtain ⟨aux_sym_10046, -, aux_sym_2177⟩ := aux_sym_2177 D C g aux_sym_10991
  obtain ⟨aux_sym_4544, -, aux_sym_8326⟩ := aux_sym_8326 D C g aux_sym_10991
  obtain ⟨aux_sym_6327, -, aux_sym_4405⟩ := aux_sym_4405 D C g aux_sym_10991
  obtain ⟨aux_sym_6317, -, aux_sym_9205⟩ := aux_sym_9205 D C g aux_sym_10991
  obtain ⟨aux_sym_5270, aux_sym_6142⟩ : ∃ aux_sym_5270, aux_sym_5270 = c1 + c2 + aux_sym_10146 + aux_sym_10046 + aux_sym_4544 + aux_sym_6327 + aux_sym_6317 + cG + 3 := ⟨_, rfl⟩
  have hk : 0 < cG * aux_sym_5270 := Nat.mul_pos hG (by omega)
  have le : aux_sym_5270 ≤ cG * (cG * aux_sym_5270) := (Nat.le_mul_of_pos_left _ hG).trans (Nat.le_mul_of_pos_left _ hG)
  refine ⟨cG * (cG * aux_sym_5270), Nat.mul_pos hG hk,
    fun p hp e eg hc c₀ Y aux_sym_886 Λ P b γ ϱ B ⟨_, ⟨h₀, hW, _, _, m0⟩, σb, h_step_28931, aux_sym_4629, _⟩ aux_sym_7898 t1 t2 hB => ?_⟩
  have aux_sym_4684 := aux_lem_16213 (p := p) (c := cG) hk
  generalize cG * (cG * aux_sym_5270) = c at *
  have gi := (grp p e eg (by omega)).1 _ (.inl (.inr rfl))
  obtain ⟨-, -, aux_sym_1252⟩ := red p e eg (by omega)
  obtain ⟨n1, aux_sym_6544⟩ := aux_sym_847 p e eg (by omega)
  replace aux_sym_2177 := aux_sym_2177 p e eg (by omega)
  have σ := e.hH.1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  obtain ⟨h₁, x1, sz, fx, ⟨f, aux_sym_1305, f1, f2, aux_sym_2616⟩, aux_sym_987, aux_sym_10449⟩ := good p e.toLoc (congrArg AuxStruct292.toAuxStruct242 eg) (by omega) Λ b ϱ B aux_sym_7898 t1 t2 hB
  have hb : b ∈ aux_sym_5566.G e.H Λ ⊤ := by
    obtain ⟨-, k, a, k', a', d⟩ := aux_sym_7898
    rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at d
    exact d ▸ mul_mem (mul_mem (aux_lem_22657 le_rfl le_top a) (aux_sym_5566.aux_lem_7219 (aux_sym_5566.aux_mem_lem_1549 _ trivial trivial))) (aux_lem_22657 le_rfl le_top a')
  obtain ⟨Q, y⟩ := aux_sym_886.ex (c * (B + 1)) P h₀ b h₁ m0 (let ⟨a, k, c, k', c', d⟩ := x1
    ⟨aux_lem_22657 le_top le_rfl a, k, aux_lem_22657 le_top le_rfl c, k', aux_lem_22657 le_top le_rfl c', d⟩) fun i j => by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.mul_le_mul_right (B + 1) (show cG ≤ c by omega))
      rw [hr, pow_add, Matrix.mul_apply, Finset.mul_sum]
      exact sum_mem fun k _ => by
        rw [mul_comm (h₀⁻¹ i k), mul_mul_mul_comm]
        exact mul_mem (sz k j) (mul_mem (pow_mem (natCast_mem _ p) r) (aux_sym_5566.aux_mem_lem_2079 (e.aux_sym_105 (by omega)) (aux_lem_26682 σ hW).1 i k))
  obtain ⟨h'', aux_sym_3042, s1⟩ := aux_sym_886.mk' _ _ _ _ _ _ m0 y
  obtain ⟨h, hΛ, s2, k, aux_sym_6175, aux_sym_6527⟩ := aux_eq_lem_4860 (aux_lem_13175 hb σb x1 (c * (B + 1)))
  obtain ⟨Δ, rfl⟩ := aux_sym_8326 p e eg (by omega) Λ Q h'' b h aux_sym_3042 (s1.symm.trans s2) hΛ ⟨k, aux_sym_6175, aux_sym_6527⟩
  obtain ⟨w, hw, aux_sym_10449⟩ := aux_sym_10449 (c * (B + 1))
  obtain ⟨z, aux_sym_7392, aux_sym_490, aux_sym_403⟩ := aux_sym_10449 _ hΛ s2 ⟨k, aux_lem_22657 le_top le_rfl aux_sym_6175, aux_sym_6527⟩
  have aux_sym_6713 : (0 : ℝ) < cG := Nat.cast_pos.2 hG
  obtain ⟨Z, ev, g', h_step_53987, aux_sym_8639, on, fg⟩ := aux_sym_4405 p e eg (by omega) Λ Q Δ z (p ^ (-1 / cG : ℝ)) aux_sym_7392 (fun i =>
    le_of_pow_le_pow_left₀ hG.ne' (by positivity) (by
      rw [← Real.rpow_natCast (p ^ _), ← Real.rpow_mul p.cast_nonneg, div_mul_cancel₀ _ aux_sym_6713.ne', Real.rpow_neg_one]; exact aux_sym_490 i))
    (by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le p1.le (by rw [le_div_iff₀ aux_sym_6713]; linarith [(Nat.one_le_cast (α := ℝ)).2 hG]))
    (by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul p.cast_nonneg]
      refine Real.rpow_lt_rpow_of_exponent_lt p1 ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ aux_sym_6713]
      linarith [(Nat.cast_lt (α := ℝ)).2 (show cG < p - 1 by omega)])
  have az := on.2.2.2.2.2
  have h_step_14061 := of_subring_lem_10 σ t1.1
  have aux_sym_10248 := of_subring_lem_10 σ on.2.2.2.2.1
  have h_step_19516 := ((of_subring_lem_10 σ hΛ).map e.K.subtype.mapMatrix).mul (aux_lem_24209 aux_sym_7392)
  have aux_sym_849 : aux_sym_8988 e.H e.μ (ϱ * w) (g' * Δ.k.map fun f => (ev f).1) :=
    ((aux_sym_8988.aux_decl_157 (h_step_14061.mul (of_subring_lem_10 σ hw.1)) h_step_19516 (by rw [← Matrix.mul_assoc]; exact aux_sym_403)).trans (aux_sym_8988.aux_decl_157 aux_sym_10248 h_step_19516 fg).symm).trans
      ⟨aux_sym_10248, _, Δ.iso.1.1.map (e.w.V.subtype.comp ev).mapMatrix, Δ.iso.2.1.map (e.w.V.subtype.comp ev), rfl⟩
  have aux_sym_5369 : ∀ η ∈ e.aux_sym_6952, ∀ c x h, aux_sym_6738 (Z.aux_decl_212 η) c x h → aux_sym_8988 e.H e.μ h (ϱ * w) := fun η m c x h a =>
    let ⟨k, a, b, d⟩ := (aux_sym_1252 _ _ _ _ az).2.2.2.2 η m c x h a
    aux_sym_8988.trans ⟨isUnit_of_mul_isUnit_left (d ▸ aux_sym_849.u), k, of_subring_lem_10 σ a, b, d⟩ aux_sym_849.symm
  have h_step_30457 : ∀ n : ℕ, γ ^ n ∈ e.aux_sym_6952 ∧ γ ^ n ∈ aux_sym_8795 D p 3 := fun n => by
    have : γ ^ n ∈ aux_sym_8795 D p 3 := Nat.rec (pow_zero γ ▸ K.aux_mem_lem_2615) (fun n ih => pow_succ γ n ▸ K.aux_lem_15787 ih h_step_28931) n
    exact ⟨aux_mem_lem_2506 this, this⟩
  have it : ∀ n : ℕ, ∃ Q', aux_sym_8668 (e.v.σ ^ n) Q Q' ∧ Y (c * (B + 1)) (P.aux_decl_212 (γ ^ n)) (h₁.map (e.σ ^ n : e.K ≃+* e.K)) Q' := fun n => by
    induction n with
    | zero =>
      obtain ⟨-, _, _, a, -⟩ := aux_sym_3042
      exact ⟨Q, aux_lem_27051 a, by rw [pow_zero, aux_eq_lem_9541]; exact y⟩
    | succ n ih =>
      obtain ⟨Q', a, a'⟩ := ih
      obtain ⟨_, _, _, _, -, a2, -⟩ := id a
      have aux_sym_5336 := aux_sym_2177 1
      rw [pow_one] at aux_sym_5336
      obtain ⟨Q'', a3⟩ := (aux_sym_5336 Q').1 _ _ _ a2
      refine ⟨Q'', ((aux_sym_2177 n Q).2 _ a).2.2.2.1 _ a3, ?_⟩
      rw [pow_succ', pow_succ', ← aux_eq_lem_12382]
      exact aux_sym_886.aux_sym_4629 _ _ _ _ _ _ a' (((aux_sym_5336 P).2 _ aux_sym_4629).2.1 _ (h_step_30457 n).1) a3
  refine ⟨f * cG, h₁, Q, Z, Δ, ⟨y, x1⟩, ⟨h_step_53987, ev, g', on.1, on.2.1, fun i => (on.2.2.1 i).trans (Real.rpow_le_rpow_of_exponent_le p1.le ?_),
    Real.rpow_lt_one_of_one_lt_of_neg p1 (div_neg_of_neg_of_pos neg_one_lt_zero (Nat.cast_pos.2 (by omega))), on.2.2.2.2⟩,
    ⟨_, _, _, az, aux_sym_849.u, L.aux_sym_10576.mul ((aux_sym_10533 σ ℂ).aux_lem_22736 on.2.2.2.2.1).2 (aux_lem_29620 Δ.iso.1.2 (e.w.V.subtype.comp ev))⟩, fun η j pp aux_sym_2646 => ?_, Nat.mul_pos aux_sym_1305 hG, ?_, (mul_dvd_mul f2 (dvd_mul_right _ _)).trans aux_sym_4684, fun i => ?_⟩
  · rw [neg_div, neg_div]
    exact neg_le_neg (one_div_le_one_div_of_le aux_sym_6713 (Nat.cast_le.2 (by omega)))
  · have h1 := aux_sym_886.uniq _ _ _ _ _ _ _ (aux_sym_886.hk _ _ _ _ η pp.1.1 y) (aux_sym_886.fr _ _ _ _ j pp.1.2.1 y) pp.1.2.2 (fx j aux_sym_2646 (aux_lem_9518 h_step_14061 aux_sym_2646 pp.2.2))
    have h2 := (n1 _ _ ((n1 _ _ (n1 _ _ ((n1 _ _ aux_sym_8639).2.2.1 η pp.1.1)).1).2.1 _ (.inl h1))).2.1 _ (.inl ((n1 _ _ aux_sym_8639).2.2.2.1 j))
    obtain ⟨c', x', h', a'⟩ := (aux_sym_1252 _ _ _ _ az).1 η pp.1.1
    have h3 := (of_ring_hom_complex_lem_46 (μ := e.μ) σ hw aux_sym_2646.2 (RingHom.id ℂ)).left h_step_14061
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (aux_lem_13553 h_step_14061).1, Matrix.one_mul, Matrix.mul_assoc] at h3
    have h4 := ((aux_sym_5369 η pp.1.1 _ _ _ a').trans h3).trans (aux_sym_849.left ((of_subring_lem_10 σ pp.1.2.1).map e.K.subtype.mapMatrix))
    exact (n1 _ _ h2).2.2.2.2 _ _ _ _ _ _ a' (az.aux_sym_53 j) h4.1 h4.f
  · exact (Nat.mul_le_mul f1 (show cG ≤ p by omega)).trans (pow_succ p cG ▸ Nat.pow_le_pow_right hp.out.pos (by omega))
  · have aux_sym_7098 := aux_sym_2616.aux_decl_214 (cG * i)
    have aux_sym_9222 := ring_hom_complex_mem_lem h_step_14061 aux_sym_987 (f * i)
    rw [← pow_mul, mul_left_comm, ← mul_assoc f] at aux_sym_9222
    rw [← mul_assoc] at aux_sym_7098
    generalize f * cG * i = n at *
    obtain ⟨Q', a, a'⟩ := it n
    have h1 := aux_sym_886.uniq _ _ _ _ _ _ _ (aux_sym_886.hk _ _ _ _ _ (h_step_30457 n).1 y) a' ((n1 _ _ (aux_sym_6544 _ _ _ m0).1).2.2.1 _ (h_step_30457 n).1) aux_sym_7098
    obtain ⟨Z', aux_sym_7014⟩ := (aux_sym_2177 n Z).1 _ _ _ az
    have h2 := (n1 _ _ ((n1 _ _ (n1 _ _ ((n1 _ _ aux_sym_8639).2.2.1 _ (h_step_30457 n).1)).1).2.1 _ (.inl h1))).2.1 _
      (.inl ((((aux_sym_2177 n Q).2 _ a).1 _ _ aux_sym_7014).2.2 aux_sym_8639))
    obtain ⟨c', x', h', a1⟩ := (aux_sym_1252 _ _ _ _ az).1 _ (h_step_30457 n).1
    obtain ⟨c₂, x₂, x₃, h₂, a2, a3, -, y', u, u', E, m, aux_sym_6587, d₂, cd₂, α₂, k₂, e1, e2, -⟩ := aux_sym_7014
    have h3 := (of_ring_hom_complex_lem_46 (μ := e.μ) σ hw aux_sym_9222 (e.v.σ ^ n : ℂ ≃+* ℂ).toRingHom).left h_step_14061
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (aux_lem_13553 h_step_14061).1, Matrix.one_mul] at h3
    have h5 := ((aux_sym_5369 1 gi.1 _ _ _ (by rw [aux_eq_lem_9541]; exact a2)).map (e.v.σ ^ n : ℂ ≃+* ℂ).toRingHom).symm
    rw [Matrix.map_mul] at h5
    have h4 := ((aux_sym_5369 _ (h_step_30457 n).1 _ _ _ a1).trans h3).trans h5
    obtain ⟨d₁, cd₁, α₁, k₁, aux_sym_7858, aux_sym_755, -⟩ := (n1 _ _ h2).2.2.2.2 _ _ _ _ _ _ a1 a3 h4.1 h4.f
    have aux_sym_838 : 3 < p := by omega
    obtain ⟨u'', aux_sym_2527, h_step_46877⟩ := aux_sym_9205 p e eg (by omega) n _ _ _ m
    obtain rfl : u' = u'' := eq_of_prime_lem_114 hp.out aux_sym_838 fun M l => aux_sym_2605.2 fun q =>
      (aux_sym_2605.1 (aux_sym_6587 M l.1 l.2.2) q).symm.trans (aux_sym_2605.1 (h_step_46877 M l.1 l.2.2) q)
    have aux_sym_6595 : aux_sym_4055 p (α₁⁻¹ * α₂) * (u' * Z.a) = Z.a * γ ^ n := by
      rw [aux_eq_lem_7517, Matrix.mul_assoc, ← show Z'.a = aux_sym_4055 p α₂ * (u' * Z.a) from e2, aux_sym_755, ← Matrix.mul_assoc, K.aux_eq_lem_12667 k₁, Matrix.one_mul]
      rfl
    have aux_sym_10895 := K.aux_lem_15787 aux_sym_2527 h_step_53987
    obtain ⟨γ₀, aux_sym_7933, aux_sym_8197⟩ := K.aux_lem_24660 (K.aux_lem_5129 (K.aux_lem_33225 k₁) k₂) (cd₁.mul_left cd₂) three_pos (K.aux_sym_10146 aux_sym_838) (by
      rw [← Matrix.mul_one (aux_sym_4055 p _), ← K.aux_eq_lem_4967 aux_sym_838 aux_sym_10895.1, ← Matrix.mul_assoc, aux_sym_6595]
      exact K.aux_lem_15787 (K.aux_lem_15787 h_step_53987 (h_step_30457 n).2) (K.aux_lem_17792 aux_sym_838 aux_sym_10895))
    have h_step_33036 : Z.y = aux_sym_47 γ₀ y' := by
      rw [← K.aux_eq_lem_2869, ← aux_sym_8197, aux_lem_12298, ← show Z'.y = AuxNs6498.aux_sym_79 α₂ y' from e1, aux_sym_7858, ← aux_lem_12298, K.aux_eq_lem_14076 k₁, aux_lem_7875]
      rfl
    refine ⟨fun N => γ₀.1 * u N, aux_sym_4055 p (aux_sym_5088 γ₀) * u', C.mul _ (RingEquiv.refl ℂ) _ _ _ _ (fun _ => γ₀.1) m
      ((C.one _ (C.wf _ _ _ _ m).2.1 _ _).2 ⟨γ₀, aux_sym_7933, h_step_33036, fun _ _ i j => by simp⟩), fun M a a' => aux_sym_2605.2 fun q => ?_,
      by rw [← aux_sym_8197, Matrix.mul_assoc, aux_sym_6595]⟩
    rw [show AuxNs6498.aux_sym_3395 (γ₀.1 * u M) = aux_sym_5088 γ₀ * AuxNs6498.aux_sym_3395 (u M) from aux_eq_lem_7136 _ _, aux_eq_lem_7517]
    exact (aux_lem_8454 (norm_nonneg _)).aux_sym_828 (aux_sym_2605.1 (aux_sym_6587 M a a') q) (norm_nonneg _) (K.aux_lem_24390 _) aux_sym_6587.int

end aux_sym_6671.aux_sym_4504
