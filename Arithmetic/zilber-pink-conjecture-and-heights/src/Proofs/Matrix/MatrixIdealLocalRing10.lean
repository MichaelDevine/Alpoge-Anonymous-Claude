import Proofs.MvPolynomial.MvpolyMatrixDetLt2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.X
open Matrix AuxStruct54 K aux_sym_6424 IsLocalRing
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 AuxStruct121 Over)
open aux_sym_5566.AuxNs3190 (mem_of_ring_hom_subring_lem)
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {L L' M d : ℕ} {a : AuxStruct121 e.w 𝒞 e.s L}
  {a' : AuxStruct121 e.w 𝒞 e.s L'} {η : a'.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : aux_sym_5046 D.n ℚ} {P P' Q : aux_sym_3628 e} {b h h' : aux_sym_5046 e.s.N e.K}
  {G G₀ k : aux_sym_5046 e.s.N e.W} {x : a.R →+* e.W}
theorem aux_lem_6617 (h3 : 3 < p) (l : 3 ∣ L) (u : aux_sym_10430 D D d α) (o : Over a a' η g α) (w : aux_decl_752 a P x h k) (y : P'.y = aux_sym_79 α P.y)
    (z : P'.E * aux_decl_38 α = P.E) : aux_decl_752 a' P' (x.comp η) h (k * g⁻¹.1.map x) := by
  obtain ⟨E, w, t⟩ := w
  obtain ⟨E', w', s⟩ := aux_eq_lem_2389 h3 l o w
  refine ⟨E', y ▸ w', eq_of_matrix_complex_lem_169 u ?_⟩
  rw [z, t, Matrix.mul_assoc _ E', s, ← Matrix.mul_assoc]
  exact congrArg (· * E) ((congrArg e.C (by rw [mul_assoc, ← Matrix.map_mul, mul_assoc, eq_of_ring_hom_lem_79, mul_one])).trans
    (aux_lem_207 e.toLoc _ ((g.1.map x).map e.W.subtype)))
theorem aux_lem_4560 (h3 : 3 < p) (l : 3 ∣ L) (l' : 3 ∣ L') (o : Over a a' η g 1) {E} (v : a.aux_sym_7508 (e.ι.comp x) P.y E)
    (w : aux_decl_752 a' P (x.comp η) h k) : aux_decl_752 a P x h (k * g.1.map x) := by
  obtain ⟨E', w, t⟩ := w
  exact ⟨E, v, by rw [t, aux_eq_lem_15347 h3 l' (aux_lem_15920 h3 l o v) w, Matrix.map_mul, ← mul_assoc, aux_lem_207 _ (_ * _), Matrix.mul_assoc]; rfl⟩
theorem aux_eq_lem_6549 (z : b * h.map e.σ * G₀.map e.W.subtype = (p : e.K) • h) (c : AuxNs4985 e.ringHomDef_149 G G₀ k) :
    b * (h * k.map e.W.subtype).map e.σ * G.map e.W.subtype = (p : e.K) • (h * k.map e.W.subtype) := by
  rw [← smul_mul_assoc, ← z, mul_assoc _ _ (k.map _), ← Matrix.map_mul, c, Matrix.map_mul, Matrix.map_mul, aux_eq_lem_317]
  simp only [mul_assoc]
theorem aux_sym_105 {F : Type} [Field F] [CharZero F] : IsUnit (2 : F) := two_ne_zero.isUnit
theorem aux_sym_7058 (u : h ∈ aux_sym_5566.G e.H ⊤ ⊤) : h.map e.σ ∈ aux_sym_5566.G e.H ⊤ ⊤ := mem_of_ring_hom_subring_lem e.σ.toRingHom aux_sym_105 (fun _ _ => trivial) u
theorem aux_sym_7642 (u : h ∈ aux_sym_5566.G e.H ⊤ e.W.toSubring) : h ∈ aux_sym_5566.G e.H ⊤ ⊤ := mem_of_ring_hom_subring_lem (.id _) aux_sym_105 (fun _ _ => trivial) u
theorem ring_hom_lem_19 (u : b ∈ aux_sym_5566.G e.H ⊤ ⊤) (w : e.aux_sym_7879 ⊤ b h G) (N : ℕ) : e.aux_sym_7879 ⊤ b (e.aux_sym_6220 b N h) (G.map (e.ringHomDef_149 ^ N : _ →+* _)) := by
  induction N with
  | zero => exact w
  | succ N i =>
    refine ⟨mul_mem u (aux_sym_7058 i.1), of_ring_hom_lem_53 w.2.1 _, ?_⟩
    rw [← aux_eq_lem_6453, aux_eq_lem_317, mul_assoc, ← Matrix.map_mul, Loc.aux_sym_6220, i.2.2, ← mul_smul_comm]
    congr 1; ext; simp
theorem aux_lem_2735 (t : Eq P Q) (f : aux_sym_2504 P h b) : aux_sym_2504 Q h b := let ⟨k, u, v, w⟩ := f; ⟨k, u, v, aux_lem_29374 t w⟩
theorem aux_mem_lem_2696 (f : aux_sym_2504 P h b) : ∃ Q, Eq P Q ∧ Q.a ∈ aux_sym_8795 D p 3 := let ⟨_, _, _, _, _, _, ⟨_, _, Q, u, v, _⟩, _⟩ := f; ⟨Q, u, v⟩
theorem aux_lem_28932 (f : aux_sym_2504 P h b) : P.AuxNs149 := let ⟨_, _, _, _, _, _, t, _⟩ := f; t.2.1
def localRingRingHomDef (e : aux_sym_6649 D 𝒞 p) : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] (_ : e.W →+* A) (g : aux_sym_5046 e.s.N A),
  auxDef_3608 e.H ⊤ g → aux_sym_5566.idealDef_9 (maximalIdeal A) g 1 → g ∈ aux_sym_5566.G e.H ⊤ ⊤
theorem aux_lem_13167 (w : auxDef_6781) (n : localRingSubringDef) : aux_sym_9184 localRingRingHomDef := (aux_lt_lem_938 n).mono fun _ ⟨_, l, u⟩ A _ _ j => u A (aux_sym_7252 w l j fun _ => trivial)
def auxDef_13529 {X : Prop} {S : aux_sym_2723} (_ : X = aux_sym_9184 S) (e : aux_sym_6649 D 𝒞 p) : Prop := S e
namespace AuxStruct224
variable (κ : AuxStruct224 e)
include κ
theorem aux_lem_10273 (u : h ∈ aux_sym_5566.G e.H ⊤ ⊤) (z : b * h.map e.σ * G₀.map e.W.subtype = (p : e.K) • h)
    (z' : b * (h * k.map e.W.subtype).map e.σ * G.map e.W.subtype = (p : e.K) • (h * k.map e.W.subtype)) : AuxNs4985 e.ringHomDef_149 G G₀ k := by
  have i : IsUnit (b * h.map e.σ) := .of_mul_eq_one (G₀.map e.W.subtype * ((p : e.K)⁻¹ • h⁻¹)) (by
    rw [← mul_assoc, z, smul_mul_smul_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.2 aux_decl_168.ne_zero), (κ.aux_sym_8570 u).1, one_smul])
  refine Matrix.map_injective (f := e.W.subtype) Subtype.val_injective (i.mul_left_cancel ?_)
  simp only [Matrix.map_mul, ← mul_assoc, aux_eq_lem_317] at z' ⊢
  rw [z, z', smul_mul_assoc]
theorem eq_of_coprime_lem_3 (f : aux_sym_2504 P h b) (w : e.aux_sym_7879 ⊤ b h G₀) (u : P.a ∈ aux_sym_8795 D p 3) (c : M.Coprime p) {a : AuxStruct121 e.w 𝒞 e.s (3 * M ^ 2)}
    (ha : a ∈ e.𝒜 _) {x E} (o : a.aux_sym_7508 x P.y E) : ∃ x₀ k, x = e.ι.comp x₀ ∧ aux_decl_752 a P x₀ h k ∧ ringHomDef_135 a e.ringHomDef_149 G₀ x₀ k := by
  obtain ⟨k, mk, aux_sym_3939, -, c₃, x₃, t, φ, G, l, fb, z⟩ := f
  obtain ⟨-, k, rfl, aux_sym_1197⟩ := κ.aux_sym_3884 mk
  have W₀ : aux_decl_752 c₃ P x₃ h k := aux_eq_lem_10663 κ.aux_lem_226 t u
  have F₀ : ringHomDef_135 c₃ e.ringHomDef_149 G₀ x₃ k := ⟨φ, l, aux_sym_1197, fun i j s => Subtype.ext (aux_sym_3939 i j s), G, fb, κ.aux_lem_10273 w.1 w.2.2 z⟩
  have c1 := Nat.coprime_one_left p
  have aux_sym_2187 := dvd_mul_right 3 (M ^ 2)
  obtain ⟨E₀, h_step_41578, -⟩ := id W₀
  obtain ⟨a₁, h₁, x₁, η₁, g₁, E₁, o₁, s₁, v₁⟩ := aux_sym_6318 (M := 1) (L := 3 * M ^ 2) (b := c₃) t.1 rfl c1 c (aux_lem_3587 (aux_lem_13786 c)) (aux_sym_778 o)
    ((aux_lem_7875 P.y).symm ▸ h_step_41578)
  obtain ⟨a₂, h₂, η, η₂, g, g₂, x₂, v, v₂, rfl, rfl, E₂, o₂⟩ := e.fld_1150.meet _ a ha a₁ h₁ _ _ _ _ _ o o₁
  obtain ⟨x₁, s⟩ := κ.aux_eq_lem_8575 h₁ t.1 v₁ s₁
  obtain ⟨x₂, rfl⟩ := κ.aux_eq_lem_8575 h₂ h₁ v₂ s
  obtain rfl : (x₂.comp η₂).comp η₁ = x₃ := RingHom.ext fun r => aux_injective_lem_259 _ (DFunLike.congr_fun s₁ r)
  exact ⟨x₂.comp η, _, rfl, aux_lem_6617 κ.aux_lem_226 aux_sym_2187 aux_lem_5485 v (aux_lem_4560 κ.aux_lem_226 aux_sym_2187 aux_sym_2187 v₂ o₂ (aux_lem_4560 κ.aux_lem_226 aux_sym_2187 dvd_rfl v₁ o₁ W₀)) (aux_lem_7875 _).symm
    (by rw [aux_eq_lem_8533, Matrix.mul_one]), κ.aux_lem_7539 h₂ κ.aux_sym_5994 κ.aux_sym_3329 ha c1 aux_lem_5485 v ((κ.aux_iff_lem_173 h₂ κ.aux_sym_5994 κ.aux_sym_3329 h₁ c1 aux_lem_5485 v₂).2
      ((κ.aux_iff_lem_173 h₁ κ.aux_sym_5994 κ.aux_sym_3329 t.1 c1 aux_lem_5485 v₁).2 F₀))⟩
theorem aux_exists_lem_111 (f : aux_sym_2504 P h b) : ∃ G, e.aux_sym_7879 ⊤ b h G := by
  obtain ⟨k, mk, aux_sym_3939, aux_sym_442, c, x, t, φ, G, l, fb, z⟩ := f
  obtain ⟨mk', k, rfl, aux_sym_1197⟩ := κ.aux_sym_3884 mk
  obtain ⟨g, aux_sym_4870, s⟩ := κ.aux_lem_24327 t.1 κ.aux_sym_5994 κ.aux_sym_3329 ⟨φ, l, fb⟩
  have i : h * k.map e.W.subtype * k⁻¹.map e.W.subtype = h := by rw [aux_lem_25977 (det_lem_27 aux_sym_1197), mul_assoc, (κ.aux_sym_8570 (aux_sym_7642 mk)).1, mul_one]
  have q := (κ.aux_sym_1573 κ.aux_sym_5994).aux_eq_lem_3176 (p := p) (aux_decl_667 (g := k) (fun i j s => Subtype.ext (aux_sym_3939 i j s)) e.ringHomDef_149)
  refine ⟨k.map e.ringHomDef_149 * G * k⁻¹, i ▸ mul_mem aux_sym_442 (aux_lem_25977 (det_lem_27 aux_sym_1197) e.W.subtype ▸ aux_sym_7642 mk'),
    ⟨_, aux_lem_31527 (aux_lem_31527 ((κ.aux_sym_1573 κ.aux_sym_5994).aux_lem_28637 κ.aux_sym_5994.1 (of_ring_hom_lem_48 aux_sym_1197 _) q) aux_sym_4870) (aux_lem_28887 aux_sym_1197), by rw [s, ← mul_assoc, q]; simp only [mul_assoc]⟩,
    i ▸ aux_eq_lem_6549 z (aux_sym_7539 (nonsing_inv_mul_cancel_right _ _ (det_lem_27 aux_sym_1197)) (det_lem_27 aux_sym_1197))⟩
variable (red : auxDef_13529 (rfl : auxDef_12687 = aux_sym_9184 _) e) (aux_sym_847 : auxDef_13529 (rfl : auxDef_996 = aux_sym_9184 _) e)
include aux_sym_847
theorem aux_mem_lem_1801 (f : aux_sym_2504 P h b) : b ∈ aux_sym_5566.G e.H ⊤ ⊤ := by
  obtain ⟨k, -, -, m⟩ := f
  obtain ⟨k', u, t⟩ := (aux_sym_847.2 P _ b m).2.1
  have := mul_mem (mul_mem m.1 (t ▸ mul_mem (aux_sym_7642 u) (aux_sym_5566.aux_lem_7219 (aux_sym_5566.aux_mem_lem_1549 _ trivial trivial)))) (κ.aux_sym_8570 (aux_sym_7058 m.1)).2.2
  rwa [mul_assoc, mul_assoc _ _ _⁻¹, (κ.aux_sym_8570 (aux_sym_7058 m.1)).1, mul_one, ← mul_assoc, (κ.aux_sym_8570 m.1).1, one_mul] at this
include red
theorem aux_lem_1180 (f : aux_sym_2504 P h b) {θ} (m : θ ∈ e.aux_sym_6952) : aux_sym_2504 (P.aux_decl_212 θ) h b := by
  obtain ⟨k, mk, aux_sym_3939, w⟩ := f
  obtain ⟨_, w', k', mk', rfl⟩ := (aux_sym_847.2 P _ b w).2.2.1 θ m
  obtain ⟨aux_sym_442, c, x, t, -⟩ := w
  obtain ⟨-, c', x', t', -⟩ := id w'
  obtain ⟨k₁, -, f₁, s⟩ := (red.2.2 P c _ _ t).2.2.2.2 θ m c' _ _ t'
  have s : e.C k' * k₁ = 1 := ((IsUnit.of_mul_eq_one _ (κ.aux_sym_8570 aux_sym_442).1).map e.K.subtype.mapMatrix).mul_left_cancel
    (((mul_assoc _ _ _).symm.trans (congrArg (· * k₁) (aux_lem_207 _ _ _).symm)).trans (s.symm.trans (mul_one _).symm))
  exact ⟨k * k', mul_mem mk mk', aux_sym_3805 aux_sym_3939 fun i j l => Subtype.ext
    (of_det_lem_7 f₁ (isUnit_det_of_left_inverse s).isRegular (s ▸ aux_sym_10933.aux_lem_30365) i j l), mul_assoc h k k' ▸ w'⟩
omit aux_sym_847
theorem aux_lem_7529 (aux_sym_6857 : localRingRingHomDef e) (m : aux_sym_7954 P h b) (s : e.AuxNs4741 h h') (w : e.aux_sym_7879 ⊤ b h' G) : ∃ Q, aux_sym_7106 P Q ∧ aux_sym_2504 Q h' b := by
  obtain ⟨aux_sym_442, c, x, t, φ, G₁, l, fb, z⟩ := m
  obtain ⟨k, mk, rfl⟩ := s
  obtain ⟨mk', k, rfl, aux_sym_1197⟩ := κ.aux_sym_3884 mk
  have cm := aux_sym_7539 (κ.aux_lem_10273 aux_sym_442 z w.2.2) (det_lem_27 aux_sym_1197)
  obtain ⟨g, aux_sym_4870, rfl⟩ := w.2.1
  obtain ⟨g₁, h_step_53817, s⟩ := κ.aux_lem_24327 t.1 κ.aux_sym_5994 κ.aux_sym_3329 ⟨φ, l, fb⟩
  have aux_sym_7426 := κ.k.aux_sym_7426 _ _ _ (aux_sym_10933.aux_lem_7800 e t.1 l) _ _ _ x (κ.aux_decl_266 κ.aux_sym_5994)
  obtain ⟨Z, ⟨lo, f⟩, -⟩ := aux_sym_7426.2 _ (aux_lem_28887 aux_sym_1197) fun i j q => aux_sym_6424.aux_sym_27 κ.aux_sym_3329 (fun a h => Ideal.mem_span_singleton.1
    ((κ.ideal_eq_lem_64 ▸ maximalIdeal.isMaximal e.W).isPrime.mem_of_pow_mem p (Ideal.mem_span_singleton.2 h))) (by
      have : k⁻¹.map e.ringHomDef_149 * aux_sym_2935 p e.H e.μ e.W = aux_sym_2935 p e.H e.μ e.W * (g * k⁻¹ * g₁⁻¹) := by
        rw [← mul_assoc, ← mul_assoc, cm, s, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (det_lem_27 h_step_53817)]
      have := congrFun₂ this i j
      obtain ⟨n, hn⟩ : ∃ n, (1 - e.H.wt i ⬝ᵥ e.μ).toNat = (1 - e.H.wt j ⬝ᵥ e.μ).toNat + (1 + n) :=
        ⟨(e.H.wt j ⬝ᵥ e.μ - e.H.wt i ⬝ᵥ e.μ - 1).toNat, by have := abs_le.1 (aux_sym_9586 e.toAuxStruct242 j); omega⟩
      rw [aux_sym_2935, mul_diagonal, diagonal_mul, hn, mul_comm, pow_add, mul_assoc, pow_add, pow_one, mul_assoc] at this
      exact ⟨_, (κ.aux_sym_5994.1.pow _).left this⟩)
  obtain ⟨x', ⟨m, Y, ty, f'⟩, -⟩ := aux_sym_7426.1 Z lo
  obtain ⟨aux_sym_10625, aux_sym_2906⟩ := κ.aux_lem_20795 t.1 (κ.aux_decl_266 κ.aux_sym_5994) m (aux_lem_3969 ty)
  have ae := (κ.aux_sym_1573 κ.aux_sym_5994).aux_lem_4144 (Z := (p : e.W) • Z) fun i q => lo i (right_ne_zero_of_mul q)
  have f := aux_sym_3805 f (aux_lem_100 f' (det_lem_27 (aux_lem_31527 aux_sym_10625 ae)))
  rw [Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ (det_lem_27 ae)] at f
  have aux_sym_1612 : Y⁻¹.map e.W.subtype ∈ _ := aux_lem_25977 (det_lem_27 aux_sym_10625) e.W.subtype ▸ (κ.aux_sym_3884 (mem_of_ring_hom_subring_lem e.W.subtype (isUnit_of_mul_isUnit_left (y := 3)
    (by norm_num; exact (κ.aux_sym_1573 κ.aux_sym_5994).aux_sym_843)) (fun w _ => w.2) (aux_sym_6857 _ (.id _) Y aux_sym_10625 (κ.ideal_eq_lem_64 ▸ aux_sym_2906)))).1
  obtain ⟨Q, aux_sym_3555, t'⟩ := (red.2.2 P c _ _ t).2.2.1 (e.ι.comp x') (fun r => (aux_sym_4537 _ _).1 (of_ring_hom_lem_107 m _ κ.aux_sym_158.ge r))
    (e.C (h * Y⁻¹.map e.W.subtype))
  obtain ⟨G', φ', l', h_step_31102⟩ := κ.exists_of_ring_hom_lem_8 t.1 κ.aux_sym_5994 κ.aux_sym_3329 x'
  refine ⟨Q, ⟨aux_sym_3555, c, _, _, _, φ, p, _, ?_, t', ?_, of_ring_hom_lem_90 ty e.ι (ideal_comap_le_of_ring_hom_lem_2 _)⟩, _, mul_mem mk' aux_sym_1612, ?_, ?_⟩
  · rwa [← aux_sym_6769, ← aux_lem_207, mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ (det_lem_27 aux_sym_10625), Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  · have := κ.aux_lem_226
    rw [show e.v.ν (p : e.w.V).1 = _ from e.v.hp.2]
    exact pow_lt_self_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast aux_decl_168.one_lt)) (by omega)
  · rw [← aux_lem_25977 (det_lem_27 aux_sym_1197), ← Matrix.map_mul]; exact aux_decl_667 f _
  · rw [mul_assoc, ← mul_assoc (k.map _), (κ.aux_sym_8570 (aux_sym_7642 mk)).1, one_mul]
    exact ⟨mul_mem aux_sym_442 (aux_sym_7642 aux_sym_1612), c, x', t', φ', G', l', h_step_31102, aux_eq_lem_6549 z
      (aux_sym_7539 (κ.of_ideal_lem_73 t.1 κ.aux_sym_5994 κ.aux_sym_3329 ⟨φ, l, fb⟩ ⟨φ', l', h_step_31102⟩ (aux_lem_3969 ty)) (det_lem_27 aux_sym_10625))⟩
end AuxStruct224
theorem aux_decl_33 (k : aux_sym_9184 AuxStruct224) : auxDef_3558 := k.mono fun _ κ => ⟨fun _ _ _ ha _ hb _ _ _ _ _ o => κ.aux_eq_lem_8575 ha hb o,
  fun _ _ _ _ f w u _ c _ ha _ _ => κ.eq_of_coprime_lem_3 f w u c ha⟩
theorem aux_sym_400 (k : aux_sym_9184 AuxStruct224) (aux_sym_6857 : aux_sym_9184 localRingRingHomDef) (red : auxDef_12687) (aux_sym_847 : auxDef_996) : auxDef_8688 := (k.aux_decl_400 (aux_sym_6857.aux_decl_400 (aux_sym_9184.aux_decl_400 red aux_sym_847))).mono
  fun _ ⟨κ, n, r, s⟩ _ _ _ => ⟨fun f => ⟨κ.aux_exists_lem_111 f, fun _ t => aux_lem_2735 t f, fun _ => κ.aux_lem_1180 r s f,
    fun N _ _ w => ring_hom_lem_19 (κ.aux_mem_lem_1801 s f) w N⟩, fun _ _ => κ.aux_lem_7529 r n⟩

end aux_sym_6671.aux_sym_4504.X
