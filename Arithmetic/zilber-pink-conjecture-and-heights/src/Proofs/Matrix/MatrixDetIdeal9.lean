import Proofs.MvPolynomial.MvpolyMatrixIdeal33
import Proofs.Derivation.DerivationMatrixDet50

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.Y
open Matrix K A MvPowerSeries IsLocalRing
open aux_sym_6424 (of_ring_hom_lem_48 aux_lem_28887 det_lem_27 aux_lem_31527 aux_lem_28096 aux_decl_667 aux_sym_3805 aux_lem_100 aux_lem_25977 eq_of_ring_hom_lem_222)
open aux_sym_10933 hiding aux_lem_33302
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 AuxStruct121)
abbrev aux_sym_10803 {Q : ∀ {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime], aux_sym_6649 D C p → ℕ → Prop} (_ : primeDef_117 Q) {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ}
  [Fact p.Prime] (e : aux_sym_6649 D C p) : Prop := Q e 0
abbrev aux_sym_4553 {Q : ∀ (_ : ℕ) {n l : ℕ}, aux_sym_7836.AuxNs4060 n l → (Fin l → ℤ) → aux_sym_5566.AuxStruct24 l → ℕ → Prop} (_ : auxDef_4276 Q) {p : ℕ} (e : Loc p) : Prop :=
  ∀ Λ, Q p e.H e.μ Λ 0
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p N N' m : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {P Q : aux_sym_3628 e} {Λ : aux_sym_5566.AuxStruct24 e.l} {h h' h₃ b : aux_sym_5046 e.s.N e.K}
  {r : aux_sym_7723 e.toLoc} {G G' Γ k k' : aux_sym_5046 e.s.N (aux_sym_4890 m e.W)} {G₀ γ : aux_sym_5046 e.s.N e.W} {ε : aux_sym_4890 m e.W →+* e.w.V} {φ : aux_sym_4890 m e.W →+* aux_sym_4890 m e.W}
theorem aux_lem_22595 : Function.Injective (aux_sym_4323 e) := Matrix.map_injective Subtype.val_injective
theorem aux_sym_9835 (u : h ∈ aux_sym_5566.G e.H Λ ⊤) : IsUnit h.det := (isUnit_iff_isUnit_det _).1 (aux_lem_2822 e.hH.1 u).2.1
theorem aux_lem_1623 (x : e.AuxNs4741 h h') : e.AuxNs4741 h' h := let ⟨k, a, b⟩ := x
  ⟨k⁻¹, (aux_lem_2822 e.hH.1 a).1, by rw [b, mul_nonsing_inv_cancel_right _ _ (aux_sym_9835 (aux_sym_2467 a))]⟩
theorem aux_lem_2684 (x : e.AuxNs4741 h h') (y : e.AuxNs4741 h' h₃) : e.AuxNs4741 h h₃ :=
  let ⟨k, a, b⟩ := x; let ⟨k', a', b'⟩ := y; ⟨k * k', mul_mem a a', by rw [b', b, Matrix.mul_assoc]⟩
theorem aux_lem_27213 (x : e.AuxNs4741 h h') : e.AuxNs4741 (e.aux_sym_6220 b N h) (e.aux_sym_6220 b N h') := by
  induction N with
  | zero => exact x
  | succ N ih => exact let ⟨k, a, q⟩ := ih; ⟨_, aux_sym_7058 (.inr rfl) a, by rw [Loc.aux_sym_6220, Loc.aux_sym_6220, q, Matrix.map_mul, Matrix.mul_assoc]⟩
theorem aux_mem_lem_2341 (x : e.aux_sym_7894 Λ e.μ b h) : b ∈ aux_sym_5566.G e.H Λ ⊤ := by
  obtain ⟨a, k, c, k', c', d⟩ := x
  have t : ∀ {k}, k ∈ aux_sym_5566.G e.H Λ e.W.toSubring → k ∈ aux_sym_5566.G e.H Λ ⊤ := fun c =>
    aux_decl_900 two_ne_zero.isUnit (.id _) (fun _ _ => trivial) le_rfl c
  have s := aux_sym_7058 (.inl rfl) a
  have := mul_mem (mul_mem a (d ▸ mul_mem (mul_mem (t c) (aux_sym_5566.aux_lem_7219 (aux_sym_5566.aux_mem_lem_1549 e.μ (u := e.ϖ) trivial trivial))) (t c'))) (aux_lem_2822 e.hH.1 s).1
  rwa [Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ (aux_sym_9835 s), mul_nonsing_inv_cancel_left _ _ (aux_sym_9835 a)] at this
theorem ring_hom_lem_19 (u : b ∈ aux_sym_5566.G e.H Λ ⊤) (w : e.aux_sym_7879 Λ b h G₀) : e.aux_sym_7879 Λ b (e.aux_sym_6220 b N h) (G₀.map (e.ringHomDef_149 ^ N : _ →+* _)) := by
  induction N with
  | zero => exact w
  | succ N ih =>
    have := aux_lem_15586 ih
    rw [pow_succ']
    exact ⟨mul_mem u this.1, this.2.1, by
      rw [Loc.aux_sym_6220, Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_smul]; exact congrArg (b * ·) this.2.2⟩
theorem aux_lem_4972 (w : e.aux_sym_7879 Λ b h G₀) : e.aux_sym_7879 ⊤ b h G₀ := ⟨aux_sym_2467 w.1, aux_lem_2943 w.2.1, w.2.2⟩
theorem aux_lem_23110 {G G' Γ} (o : auxDef_1028 e.toLoc r Λ N b h h' G G' Γ) : auxDef_1028 e.toLoc r ⊤ N b h h' G G' Γ :=
  let ⟨G₀, G₀', γ, w, w', q, s, ⟨g₀, α, α', β, β', a1, a2, a3⟩, n⟩ := o
  ⟨G₀, G₀', γ, aux_lem_4972 w, aux_lem_4972 w', q, ⟨⟨aux_lem_2943 s.wn.1, aux_lem_2943 s.wn.2⟩, aux_sym_7817 s.up, s.aux_sym_1126⟩,
    ⟨g₀, α, α', β, β', a1, fun k m => ⟨aux_lem_33302 (a2 k m).1, (a2 k m).2⟩, a3⟩, n⟩
variable (ε) in
def ringHomComplexDef_26 : Prop := (∀ i, ε (X i) ∈ maximalIdeal e.w.V) ∧ ∃ s : e.K →+* ℂ, s.comp e.W.subtype = e.w.V.subtype.comp (ε.comp C)
variable (Λ N G) in
def aux_sym_3755 : Prop := ∀ ε, ringHomComplexDef_26 ε → ∃ g ∈ aux_sym_5566.G e.H Λ (⊤ : Subring ℂ), aux_sym_3836 e (G.map ε) = (p : ℂ) ^ N • g
theorem aux_sym_3755.mul (a : aux_sym_3755 N Λ G) (b : aux_sym_3755 N' Λ G') : aux_sym_3755 (N + N') Λ (G * G') := fun ε c =>
  let ⟨_, u, v⟩ := a ε c; let ⟨_, u', v'⟩ := b ε c
  ⟨_, mul_mem u u', by rw [Matrix.map_mul, map_mul, v, v', smul_mul_smul_comm, pow_add]⟩
theorem aux_sym_3755.aux_sym_53 (w : ringHomDef_14 p e.ringHomDef_149 φ) (a : aux_sym_3755 N Λ G) : aux_sym_3755 N Λ (G.map φ) := fun ε ⟨c, s, t⟩ => a (ε.comp φ)
  ⟨fun i => by rw [RingHom.comp_apply, w.2.2.1, map_pow]; exact Ideal.pow_mem_of_mem _ (c i) _ (aux_decl_168 (p := p)).pos,
    s.comp e.σ.toRingHom, RingHom.ext fun x => (RingHom.congr_fun t (e.ringHomDef_149 x)).trans (congrArg (fun z => (ε z : ℂ)) (w.2.2.2 x).symm)⟩
theorem ring_hom_lem_7 (u : h ∈ aux_sym_5566.G e.H Λ ⊤) (q : aux_sym_4323 e γ = (p : e.K) ^ N • h) : aux_sym_3755 N Λ (γ.map (C : _ →+* aux_sym_4890 m e.W)) := fun ε ⟨_, s, t⟩ =>
  ⟨_, aux_decl_900 two_ne_zero.isUnit s (fun _ _ => trivial) le_rfl u, by
    rw [← map_natCast s, ← map_pow, ← eq_of_ring_hom_lem_61, ← q]; exact Matrix.ext fun i j => (RingHom.congr_fun t _).symm⟩
theorem aux_sym_3755.aux_sym_7757 (w : ringHomDef_14 p e.ringHomDef_149 φ) (a : aux_sym_3755 1 Λ G) (b : aux_sym_3755 N Λ Γ) : aux_sym_3755 (2 * N) Λ (aux_sym_7757 φ G Γ N) := by
  have u : ∀ n : ℕ, aux_sym_3755 N Λ (Γ.map (φ ^ n : _ →+* _)) ∧ aux_sym_3755 n Λ (aux_decl_495 φ G n) := fun n => by
    induction n with
    | zero => exact ⟨b, fun ε _ => ⟨1, one_mem _, by rw [aux_decl_495, aux_sym_341, map_one, pow_zero, one_smul]⟩⟩
    | succ n ih => exact ⟨by rw [pow_succ']; exact (ih.1.aux_sym_53 w :), (ih.2.aux_sym_53 w).mul a⟩
  exact two_mul N ▸ (u N).1.mul (u N).2
variable (E : aux_sym_2532 e) (aux_sym_6886 : powerSeriesIdealRingHomDef)
include E
theorem aux_sym_3329 : Lift p e.ringHomDef_149 := (E.aux_sym_7314.2 p e.toLoc).2.2.2.1
theorem aux_mem_lem_657 {Y : aux_sym_5046 e.s.N e.w.V} (a : auxDef_3608 e.H Λ Y) (c : aux_sym_5566.idealDef_9 (maximalIdeal _) Y 1) : aux_sym_3836 e Y ∈ aux_sym_5566.G e.H Λ ⊤ :=
  let ⟨_, aux_sym_3824, aux_sym_1959⟩ := E.G; (E.aux_decl_416 e.ι (aux_sym_3824.aux_sym_3679 (map_natCast e.ι _ ▸ aux_sym_1959.map e.ι) a c)).2.2 _
theorem aux_decl_53 {G G' Γ h₁ h₂} (o : auxDef_1028 e.toLoc r Λ N b h h' G G' Γ) (x : e.AuxNs4741 h₁ h) (y : e.AuxNs4741 h' h₂) : e.aux_sym_1601 N (h₁⁻¹ * h₂) := by
  obtain ⟨_, _, γ, w, -, q, s, -⟩ := o
  obtain ⟨γ', t⟩ := s.up.2.1
  obtain ⟨_, x, rfl⟩ := x
  obtain ⟨_, y, rfl⟩ := y
  obtain ⟨j, -, rfl⟩ := E.aux_sym_10449.1 x
  obtain ⟨j', -, rfl⟩ := E.aux_sym_10449.1 y
  have u : (p : e.K) ^ N • h' = h₁ * aux_sym_4323 e j * aux_sym_4323 e γ' := aux_sym_6424.aux_eq_lem_12856 (aux_sym_5716.pow N) (by
    rw [← Matrix.smul_mul, ← q, Matrix.mul_assoc, smul_smul, ← pow_add, ← two_mul]
    exact (by rw [t, eq_of_ring_hom_lem_61, aux_sym_341, map_pow, map_natCast, Matrix.mul_smul, Matrix.mul_one] : _ = h' * (γ * γ').map e.W.subtype).trans
      (congrArg (h' * ·) Matrix.map_mul))
  have v : (p : e.K) ^ N • (h₁⁻¹ * (h' * aux_sym_4323 e j')) = aux_sym_4323 e (j * γ' * j') := by
    rw [← Matrix.mul_smul, ← Matrix.smul_mul, u, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _
      (isUnit_of_mul_isUnit_left (det_mul h₁ _ ▸ aux_sym_9835 w.1)), map_mul, map_mul, Matrix.mul_assoc]
  exact fun a b => (congrArg (· a b ∈ e.W) v).mpr ((j * γ' * j') a b).2
theorem aux_lem_17123 (Δ : AuxNs444 Λ P) : ringHomDef_14 p e.ringHomDef_149 Δ.a.φ := ⟨E.aux_decl_88, aux_sym_3329 E, fun i => (Δ.ok.2.1 i).2, Δ.ok.2.2⟩
theorem aux_sym_7187 {aux_sym_1652 : ringHomDef_120} (nb : aux_sym_4553 aux_sym_1652 e.toLoc) (Δ : AuxNs444 Λ P) (φ i) : derivationRingHomSumDef e.H Δ.a (e.aux_sym_78 Δ.c φ) (Δ.a.d i) (.id _) Δ.F Δ.k⁻¹ := by
  obtain ⟨f1, -, φ, G, f, aux_sym_2616, aux_sym_9157⟩ := Δ.iso
  obtain ⟨-, _, -, u⟩ := Δ.aux_sym_3947
  have o := Δ.ok.1
  exact nb Λ _ _ _ o _ _ _ _ ⊤ _ e.ringHomDef_149 Δ.a.φ (.id _) Δ.F Δ.a.G G _ (aux_lem_7800 e u.1 f) (aux_lem_17123 E Δ)
    ⟨1, (E.K Λ).aux_sym_62 o (ideal_of_prime_lem_6 aux_decl_168 E.aux_lem_226 o.pad.1) Δ.a.φ, (one_mul _).symm⟩ aux_sym_2616 (aux_lem_28022 aux_sym_9157 ((isUnit_iff_isUnit_det _).1 f1.1)) _
    (aux_eq_zero_lem_574 (aux_sym_3329 E) (E.aux_sym_7314.2 p e.toLoc).2.2.2.2.1.2 o.pad.1 _ C)
theorem le_of_ideal_lem_15 {t : e.w.V} (l : e.v.ν t < 1) (d : t ∣ p) (c : AuxNs462 (Ideal.span {t}) (e.ι.comp constantCoeff) ε) :
    (∀ x, ε (C x) = e.ι x) ∧ ∀ i, e.v.ν (ε (X i)).1 ≤ e.v.ν t :=
  ⟨RingHom.congr_fun (aux_eq_lem_14902 (x := e.ι) (x' := ε.comp C) aux_decl_168 (aux_sym_3329 E) (E.aux_sym_7314.2 p e.toLoc).2.2.2.2.1.2 (fun z h => aux_lem_465 (aux_sym_7045 E.v l d) fun k =>
    Ideal.span_singleton_pow t k ▸ Ideal.mem_span_singleton.2 (h k)) d fun f => c (C f)),
    fun i => aux_iff_lem_35.1 (by simpa using Ideal.mem_span_singleton.1 (c (X i)))⟩
include aux_sym_6886
theorem aux_sym_3408 (a : auxDef_3608 e.H Λ k) (u : aux_sym_4323 e (k.map constantCoeff) ∈ aux_sym_5566.G e.H Λ ⊤) : aux_sym_3755 0 Λ k := fun ε c => by
  obtain ⟨g, g1, g2⟩ := ring_hom_lem_7 (m := m) (N := 0) u (by rw [pow_zero, one_smul]) ε c
  have a' := of_ring_hom_lem_48 (of_ring_hom_lem_48 (of_ring_hom_lem_48 a constantCoeff) C) ε
  have n := aux_sym_3679 aux_sym_6886 aux_decl_168 E.aux_decl_88 (aux_sym_3329 E) (u := (ε.comp C).comp constantCoeff) (v := ε) rfl (fun i => by simp) c.1
  refine ⟨_, mul_mem (aux_mem_lem_657 E (aux_lem_31527 (of_ring_hom_lem_48 a ε) (aux_lem_28887 a')) fun i j => ?_) g1, ?_⟩
  · rw [← aux_decl_340 a', ← Matrix.sub_mul, mul_apply]
    exact sum_mem fun l _ => Ideal.mul_mem_right _ _ (n (k i l))
  · rw [← Matrix.mul_smul, ← g2, ← map_mul, nonsing_inv_mul_cancel_right _ _ (det_lem_27 a')]
theorem aux_lem_14284 (u : b ∈ aux_sym_5566.G e.H Λ ⊤) (a : aux_sym_1456 p e.H e.μ Λ G) (w : e.aux_sym_7879 Λ b h (G.map constantCoeff)) : aux_sym_3755 1 Λ G := by
  have s := mul_mem u (aux_sym_7058 (.inl rfl) w.1)
  have := ring_hom_lem_7 (m := m) (N := 1) (mul_mem (aux_lem_2822 e.hH.1 s).1 w.1) (by
    rw [pow_one, ← Matrix.mul_smul, ← w.2.2, nonsing_inv_mul_cancel_left _ _ (aux_sym_9835 s)]; rfl : aux_sym_4323 e (G.map constantCoeff) = _)
  obtain ⟨g, a, rfl⟩ := a
  have a' := of_ring_hom_lem_48 (of_ring_hom_lem_48 a constantCoeff) (C : _ →+* aux_sym_4890 m e.W)
  have := this.mul (aux_sym_3408 E aux_sym_6886 (aux_lem_31527 (aux_lem_28887 a') a) (by
    rw [Matrix.map_mul, aux_lem_25977 (det_lem_27 a')]
    exact (congrArg (aux_sym_4323 e) (aux_decl_274 (of_ring_hom_lem_48 a constantCoeff))).symm ▸ (map_one (aux_sym_4323 e)).symm ▸ one_mem _))
  rwa [Matrix.map_mul, Matrix.map_mul, eq_of_ring_hom_lem_222, eq_of_ring_hom_lem_222, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ (det_lem_27 a')] at this
theorem aux_sym_3947 (aux_sym_4960 : ∀ P Q : aux_sym_3628 e, aux_sym_7106 P Q → aux_sym_7106 Q P) (Δ : AuxNs444 Λ P) (m : aux_sym_7954 P h b) : Δ.k.map constantCoeff ∈ aux_sym_5566.G e.H ⊤ ⊤ ∧
    e.AuxNs4741 h Δ.h ∧ e.aux_sym_7879 Λ b Δ.h (Δ.a.G.map constantCoeff) := by
  obtain ⟨f1, -, φ, G, f, aux_sym_2616, aux_sym_9157⟩ := Δ.iso
  obtain ⟨i, P₀, n, u⟩ := Δ.aux_sym_3947
  have q := aux_sym_135 aux_sym_6886 aux_decl_168 (aux_lem_17123 E Δ)
  have a := of_ring_hom_lem_48 (⟨f1, fun _ _ _ => trivial⟩ : auxDef_3608 e.H ⊤ Δ.k) constantCoeff
  obtain ⟨c, G₁, x, m⟩ := E.aux_sym_4542 m
  obtain ⟨_, _, v, aux_sym_8270⟩ := aux_exists_lem_365 E.aux_lem_226 u (aux_sym_4960 _ _ n).1 m.2.1
  obtain ⟨x', j, G', rfl, aux_sym_7167, m'⟩ := E.aux_eq_lem_11867 m aux_mem_lem_2575 ((congrArg (aux_sym_6738 · Δ.c _ _) (aux_sym_6640 P)).mpr v)
  rw [aux_sym_6640] at m'
  obtain ⟨Y, y, -⟩ := ((E.K ⊤).ty _ _ _ (aux_decl_7 u.1) _ _ _ _ _ E.aux_decl_266 (E.aux_lem_87 aux_sym_8270)).1
  have z : Δ.h * aux_sym_4323 e (Δ.k.map constantCoeff) = h * aux_sym_4323 e j * aux_sym_4323 e Y :=
    aux_lem_11776 ((map_mul _ _ _).trans ((E.aux_sym_5103 (aux_sym_4960 _ _ n) u m'.2.1 (E.t y)).trans (map_mul (aux_sym_3549 e) _ _).symm))
  have aux_sym_2778 := E.aux_sym_3679 u.1 y
  have aux_sym_5336 := E.aux_decl_209 a ((E.aux_decl_416 e.W.subtype (by
    rw [← nonsing_inv_mul_cancel_left _ (aux_sym_4323 e _) (aux_sym_9835 i), z]
    exact mul_mem (aux_sym_2467 (aux_lem_2822 e.hH.1 i).1) (mul_mem m'.1 ((E.aux_decl_416 (.id _) aux_sym_2778).2.2 _)))).2.2 _)
  have z' : h * aux_sym_4323 e j * aux_sym_4323 e Y * aux_sym_4323 e (Δ.k.map constantCoeff)⁻¹ = Δ.h := by
    rw [← z, Matrix.mul_assoc, ← map_mul, aux_decl_340 a, map_one, Matrix.mul_one]
  refine ⟨aux_sym_5336, ⟨_, E.aux_sym_10449.2 ⟨_, mul_mem (mul_mem aux_sym_7167 aux_sym_2778) (E.aux_decl_416 (.id _) aux_sym_5336).2.1, rfl⟩, by
    rw [← z', map_mul, map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]⟩, i, of_ring_hom_lem_53 Δ.ok.1.wn _, ?_⟩
  have := aux_sym_7737 (aux_sym_7737 m'.2.2.2 (((E.fb 3 _ u.1 _).2 _ ((E.aux_sym_294 u.1 f).1 (of_ring_hom_lem_119 aux_sym_2616 _ q))).2 _ _ _ m'.2.2.1 y)) (aux_lem_28022 (aux_decl_902 aux_sym_9157 _ q) (det_lem_27 a))
  rwa [z'] at this
theorem aux_decl_983 : IsReduced (e.W ⧸ Ideal.span {(p : e.W)}) :=
  have : (Ideal.span {(p : e.W)}).IsPrime := E.aux_sym_4537 ▸ (maximalIdeal.isMaximal e.W).isPrime
  inferInstance
theorem ideal_eq_lem_16 {aux_sym_445 : idealRingHomDef_10} (aux_sym_4233 : aux_sym_4553 aux_sym_445 e.toLoc) (Δ : AuxNs444 Λ P) (aux_sym_3055 : e.aux_sym_7879 Λ b Δ.h (Δ.a.G.map constantCoeff)) (sl : e.AuxNs4741 h₃ Δ.h)
    {G : aux_sym_5046 e.s.N (aux_sym_4890 1 e.W)} (wn : aux_sym_1456 p e.H e.μ Λ G) (w : e.aux_sym_7879 Λ b h₃ (G.map constantCoeff)) :
    ∃ ξ κ Y, AuxStruct302 p e.H e.μ Λ Δ.a r.φ₁ G ξ κ ∧ aux_sym_6522 e.H Δ.a (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) Y ∧ aux_sym_3755 0 Λ κ ∧
      κ.map constantCoeff * Y ∈ aux_sym_5566.G e.H ⊤ ⊤ ∧ Δ.h = h₃ * aux_sym_4323 e (κ.map constantCoeff * Y) := by
  obtain ⟨_, s2, aux_sym_7098⟩ := sl
  obtain ⟨j, aux_sym_7167, rfl⟩ := E.aux_sym_10449.1 s2
  have o := Δ.ok.1
  have aux_sym_4350 : aux_sym_4323 e j ∈ aux_sym_5566.G e.H Λ ⊤ := by
    rw [← nonsing_inv_mul_cancel_left _ (aux_sym_4323 e j) (aux_sym_9835 w.1), ← aux_sym_7098]; exact mul_mem (aux_lem_2822 e.hH.1 w.1).1 aux_sym_3055.1
  have cm : AuxNs4985 e.ringHomDef_149 (Δ.a.G.map constantCoeff) (G.map constantCoeff) j := aux_lem_22595 ((E.aux_decl_336 (aux_sym_2467 w.1) w.2.2).1.mul_left_cancel (by
    have := aux_sym_3055.2.2
    rw [aux_sym_7098, Matrix.map_mul, ← Matrix.smul_mul, ← w.2.2] at this
    simp only [map_mul, Matrix.mul_assoc] at this ⊢
    exact this.symm))
  have fb : aux_sym_7528 p e.H Δ.a e.ringHomDef_149 constantCoeff (Δ.a.G.map constantCoeff) :=
    ⟨1, by rw [aux_sym_135 aux_sym_6886 aux_decl_168 (aux_lem_17123 E Δ)]; exact (E.K Λ).aux_sym_62 o E.aux_decl_266 _, (one_mul _).symm⟩
  obtain ⟨z, ⟨a1, a2, a3, Y, y, rfl⟩, -⟩ := aux_sym_4233 Λ _ _ _ o _ _ _ r.φ₁ constantCoeff _ G j r.aux_sym_9569.1 (aux_decl_983 E aux_sym_6886) fb wn
    ⟨(E.aux_decl_416 (.id _) aux_sym_7167).1.1, fun a b c => aux_lem_29800 aux_sym_4350 a b fun d => c (Subtype.ext d)⟩ cm
  obtain ⟨y2, h_step_28263, -⟩ := ((E.K Λ).ty _ _ _ o _ _ _ _ _ E.aux_decl_266 y.1).2 Y y
  obtain ⟨_, aux_sym_3824, aux_sym_1959⟩ := E.G
  refine ⟨z.1, z.2, Y, ⟨a1, a2, a3⟩, y, aux_sym_3408 E aux_sym_6886 a1 ?_, aux_sym_7167, aux_sym_7098⟩
  rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (det_lem_27 y2), map_mul]
  exact mul_mem aux_sym_4350 ((E.aux_decl_416 (.id _) (aux_sym_3824.aut aux_sym_1959 (aux_sym_3824.aux_sym_3679 aux_sym_1959 y2 (E.aux_sym_4537 ▸ h_step_28263))).2).2.2 _)
theorem ideal_ring_hom_mem_lem_4 {aux_sym_1652 : ringHomDef_120} (nb : aux_sym_4553 aux_sym_1652 e.toLoc) {aux_sym_445 : idealRingHomDef_10} (aux_sym_4233 : aux_sym_4553 aux_sym_445 e.toLoc) (aux_sym_4960 : ∀ P Q : aux_sym_3628 e, aux_sym_7106 P Q → aux_sym_7106 Q P) (Δ : AuxNs444 Λ P)
    (m : aux_sym_7954 P h b) (sl : e.AuxNs4741 h h₃) {G : aux_sym_5046 e.s.N (aux_sym_4890 1 e.W)} (wn : aux_sym_1456 p e.H e.μ Λ G) (w : e.aux_sym_7879 Λ b h₃ (G.map constantCoeff)) :
    ∃ (ξ : aux_sym_4890 Δ.m e.W →+* aux_sym_4890 1 e.W) (κ : aux_sym_5046 e.s.N (aux_sym_4890 1 e.W)) (P' : aux_sym_3628 e), auxDef_3608 e.H Λ κ ∧ AuxNs6441 e.H e.μ κ ∧ aux_sym_3755 0 Λ κ ∧
      AuxNs462 (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) ∧ aux_sym_7106 P P' ∧ P'.a ∈ aux_sym_8795 D p 3 ∧ aux_sym_2504 P' h₃ b ∧
      auxDef_12272 Δ.c r P' h₃ G (ξ.comp Δ.F) (κ * Δ.k.map ξ) := by
  obtain ⟨aux_sym_5336, s1, aux_sym_3055⟩ := aux_sym_3947 E aux_sym_6886 aux_sym_4960 Δ m
  obtain ⟨ξ, κ, Y, fa, y, h_step_30214, aux_sym_7167, aux_sym_7098⟩ := ideal_eq_lem_16 (r := r) E aux_sym_6886 aux_sym_4233 Δ aux_sym_3055 (aux_lem_2684 (aux_lem_1623 sl) s1) wn w
  obtain ⟨f1, f2, φ, F, f, aux_sym_2616, aux_sym_9157⟩ := Δ.iso
  obtain ⟨-, P₀, n, u⟩ := Δ.aux_sym_3947
  have o := Δ.ok.1
  have K := E.K Λ
  have aux_sym_1197 : auxDef_3608 e.H ⊤ Δ.k := ⟨f1, fun _ _ _ => trivial⟩
  have z := aux_sym_6886 p 1 _ _ aux_decl_168 E.aux_decl_88 (aux_sym_3329 E)
  have q := aux_sym_135 aux_sym_6886 aux_decl_168 r.aux_sym_9569.1
  have aux_sym_425 := aux_lem_9779 K o (E.K ⊤) (aux_lem_7800 e u.1 f) aux_sym_1197 (aux_sym_7187 E nb Δ φ) f2 aux_sym_2616 aux_sym_9157 le_top z.2.2.1 (z.2.1 _ r.aux_sym_9569.1) fa
  obtain ⟨Y', hY, ty⟩ : ∃ Y', (Δ.k.map (constantCoeff.comp ξ))⁻¹ * Y * Δ.k.map constantCoeff = Y' ∧ aux_sym_6522 e.H (aux_sym_78 Δ.c)
      (Ideal.span {(p : e.W)}) (constantCoeff.comp Δ.F) (constantCoeff.comp (ξ.comp Δ.F)) Y' :=
    ⟨_, rfl, aux_lem_27110 (pull K o (E.K ⊤) (aux_lem_7800 e u.1 f) aux_sym_1197 (aux_sym_7187 E nb Δ φ) E.aux_decl_266 y.1 y) (aux_sym_78 Δ.c).φ (aux_sym_78 Δ.c).G⟩
  have aux_sym_2778 := E.aux_sym_3679 u.1 ty
  have t := E.t ty
  have e1 : (κ * Δ.k.map ξ).map constantCoeff * Y' = κ.map constantCoeff * Y * Δ.k.map constantCoeff := by
    rw [← hY, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc _ Y, Matrix.mul_assoc _ Y]
    exact congrArg _ (mul_nonsing_inv_cancel_left (Δ.k.map (constantCoeff.comp ξ)) _ (det_lem_27 (of_ring_hom_lem_48 aux_sym_1197 _)))
  obtain ⟨P', r', v⟩ := aux_exists_lem_293 E.aux_lem_226 u (iff_of_ring_hom_lem_3.1 t.aux_sym_117) (aux_sym_3549 e (h₃ * aux_sym_4323 e ((κ * Δ.k.map ξ).map constantCoeff)))
  have n' : aux_sym_7106 P P' := E.trans n (aux_lem_1942 r' (by
    rw [show aux_sym_3836 e (Y'.map e.ι) = aux_sym_3549 e (aux_sym_4323 e Y') from rfl, ← map_mul (aux_sym_3549 e), Matrix.mul_assoc, ← map_mul (aux_sym_4323 e), e1, map_mul (aux_sym_4323 e) (_ * _),
      ← Matrix.mul_assoc, ← aux_sym_7098, map_mul (aux_sym_3549 e)]
    exact u) v t)
  obtain ⟨y', a', E', s, aux_sym_5702, on⟩ := aux_mem_lem_1410 v
  have aux_sym_5555 : (κ * Δ.k.map ξ).map constantCoeff ∈ aux_sym_5566.G e.H ⊤ ⊤ := by
    rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (det_lem_27 (E.aux_decl_416 (.id _) aux_sym_2778).1), e1]
    exact mul_mem (mul_mem aux_sym_7167 aux_sym_5336) (E.aux_decl_416 (.id _) aux_sym_2778).2.1
  refine ⟨ξ, κ, _, fa.1, fa.2.1, h_step_30214, y.1, aux_lem_1231 n' s, aux_sym_5702, ?_, ⟨φ, f, aux_sym_425⟩, E', on, rfl⟩
  obtain ⟨-, aux_sym_6691, F', aux_sym_5404, aux_sym_9087⟩ := aux_sym_425
  exact ⟨_, E.aux_sym_10449.2 ⟨_, aux_sym_5555, rfl⟩, aux_decl_667 (aux_decl_667 aux_sym_6691 _) _, mul_mem (aux_sym_2467 w.1) ((E.aux_decl_416 (.id _) aux_sym_5555).2.2 _), Δ.c, _, aux_sym_4737 v s, φ, _, f,
    of_ring_hom_lem_119 aux_sym_5404 _ q, aux_sym_7737 w.2.2 (aux_decl_902 aux_sym_9087 _ q)⟩

end aux_sym_6671.aux_sym_4504.Y
