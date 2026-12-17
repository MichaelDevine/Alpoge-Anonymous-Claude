import Proofs.MvPolynomial.MvpolyPolyMatrixDefs9

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxStruct4
open aux_sym_6671 aux_sym_6671.AuxStruct54 aux_sym_6671.aux_sym_2962 aux_sym_6671.aux_sym_2962.AuxNs2466 Matrix Complex Filter Topology
open aux_sym_9078 (aux_sym_5591)
open aux_sym_10665 (aux_sym_364 aux_sym_4497)
open aux_sym_10665.P (aux_sym_4150)
open aux_sym_298.aux_sym_9507 (aux_lem_7335)

section
variable {D : AuxStruct54} {K : AuxStruct76 D} (H : aux_sym_10496) {k w r M : ℕ} {θ θ' θ₂ : aux_sym_3583 D.n ℝ → Fin r → ℂ} {ψ ψ₂ : aux_sym_3583 D.n ℝ → aux_sym_3583 D.n ℝ} {J J₂ f f' : aux_sym_6710 D}
  {x y : aux_sym_3583 D.n ℝ} {z z' : ℂ × aux_sym_3583 D.n ℂ} {ξ : aux_sym_3583 D.n ℂ} {d d₂ : aux_sym_8668 D} {g e : aux_sym_5046 D.n ℝ} {σ : ℂ ≃+* ℂ} {γ : aux_sym_5527 D.n}
variable (K k θ θ' ψ J x z ξ) in
def aux_sym_3623 : Prop := ∀ i, aux_sym_9604 K k (θ' · i) z =ᶠ[𝓝[D.X] x] aux_decl_220 k ψ J (aux_sym_9604 K k (θ · i) (0, ξ))
variable (K k θ x ξ σ) in
def AuxStruct26 : Prop := ∃ (d : aux_sym_8668 D) (θ' : _) (ψ : _) (J : _) (z : _), d.σ = σ ∧ K.aux_sym_733 d k θ θ' ∧ aux_sym_9593 K k θ θ' ψ J d.y' ∧ ψ d.y' = x ∧ aux_sym_3623 K k θ θ' ψ J d.y' z ξ
section
variable {R : Type} [Field R] [CharZero R]
theorem rep (l : aux_sym_3583 D.n R →ₗ[R] R) : ∃ w, ∀ a, l a = w ⬝ᵥ aux_sym_9261 D.L R *ᵥ a := by
  obtain ⟨w, h⟩ := vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (L.det_ne_zero_lem_7 (R := R) D.mem).isUnit) fun i => l (Pi.single i 1)
  exact ⟨w, fun a => by rw [dotProduct_mulVec, show w ᵥ* _ = _ from h, aux_decl_33 a, map_sum, ← aux_decl_33 a]; simp [dotProduct, mul_comm]⟩
theorem aux_sym_115 {w : aux_sym_3583 D.n R} (h : ∀ a, w ⬝ᵥ aux_sym_9261 D.L R *ᵥ a = 0) : w = 0 :=
  eq_zero_of_vecMul_eq_zero (L.det_ne_zero_lem_7 D.mem) (dotProduct_eq_zero _ fun a => (dotProduct_mulVec _ _ _).symm.trans (h a))
theorem aux_sym_3853 (l : aux_sym_3583 D.n R →ₗ[R] R) (h : ∀ u v, l (ad D.L R u *ᵥ v) = 0) (x : aux_sym_3583 D.n R) : l x = 0 := by
  obtain ⟨w, e⟩ := rep l
  rw [e, L.trace_eq_lem_82, show ad D.L R w = 0 from mulVec_injective (funext fun u => by
    rw [L.aux_eq_lem_10312, aux_sym_115 (w := ad D.L R u *ᵥ w) fun v => by rw [L.aux_eq_lem_8861, ← e, h, neg_zero], neg_zero, zero_mulVec]), zero_mul, trace_zero]
end
theorem aux_decl_380 {V : Submodule ℝ (aux_sym_3583 r ℝ)} {A : aux_sym_5046 r ℝ} {x : aux_sym_3583 r ℝ} (h : ∀ t : ℝ, NormedSpace.exp (t • A) *ᵥ x - x ∈ V) : A *ᵥ x ∈ V :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).1 fun l m => (AuxNs4467.aux_sym_3501 A x l).unique
    ((hasDerivAt_const 0 (l x)).congr_of_eventuallyEq (.of_forall fun t => sub_eq_zero.1 ((map_sub l _ _).symm.trans
      ((Submodule.mem_dualAnnihilator l).1 m _ (h t)))))
theorem aux_decl_411 (A B : aux_sym_5046 r ℝ) : (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem aux_eq_lem_10805 (γ : aux_sym_5527 D.n) : aux_sym_364 D γ = (L.aux_sym_7426 ℝ γ).map ofReal := Matrix.ext fun _ _ => (ofReal_intCast _).symm
theorem aux_decl_76 {A B : aux_sym_5046 D.n ℂ} (h : Aᵀ * aux_sym_9261 D.L ℂ = aux_sym_9261 D.L ℂ * B) (u v : aux_sym_3583 D.n ℂ) :
    (A *ᵥ u) ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ v = u ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ B *ᵥ v := by rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, h, mulVec_mulVec]
theorem aux_sym_2758 (aux_sym_1889 : submoduleDef_111 D e) (v : aux_sym_3583 D.n ℂ) : e.map ofReal *ᵥ (v - e.map ofReal *ᵥ v) = 0 := by
  rw [mulVec_sub, mulVec_mulVec, ← aux_decl_411, AuxNs4467.aux_sym_273 aux_sym_1889, sub_self]
theorem aux_sym_1489 (aux_sym_1889 : submoduleDef_111 D e) (h : e.map ofReal *ᵥ ξ = 0) (p) : K.V (0, ξ) p = 0 := by
  have c := AuxNs4467.aux_sym_9789 aux_sym_1889
  have b : e.map ofReal *ᵥ D.e2 (-(K.B *ᵥ p.2)) *ᵥ ξ = 0 := by
    rw [mulVec_mulVec, show _ * D.e2 _ = D.e2 _ * _ from (((Commute.one_left _).add_left (c _)).add_left
      ((Commute.pow_left (c _) 2).smul_left _)).symm, ← mulVec_mulVec, h, mulVec_zero]
  rw [aux_eq_lem_8122]
  generalize D.e2 (-(K.B *ᵥ p.2)) *ᵥ ξ = u at b ⊢
  rw [aux_sym_9029 K (by rw [aux_sym_298.aux_sym_9507.aux_eq_lem_4368, show D.aux_sym_905 D.y₀ *ᵥ u = 0 by rw [AuxStruct54.aux_sym_905, ← AuxNs4467.aux_eq_lem_1708 aux_sym_1889 aux_sym_4150, c.ad, ← c, ← mulVec_mulVec, b, mulVec_zero]]; simp),
    show aux_sym_358 D u = (D.aux_sym_68 D.y₀ * ad D.L ℂ u).trace from rfl, ← AuxNs4467.aux_eq_lem_7527 aux_sym_1889 aux_sym_4150, mul_assoc, trace_mul_comm, mul_assoc, c, ← c.ad, b, L.aux_eq_zero_lem_1359]
  simp
include H
theorem aux_decl_192 (aux_sym_1889 : submoduleDef_111 D e) (hy : y ∈ D.X) {W : Submodule ℂ (aux_sym_3583 D.n ℂ)} (a : ∀ γ ∈ D.aux_sym_5807 3, ∀ v ∈ W, aux_sym_364 D γ *ᵥ v ∈ W)
    (b : ∀ v, D.pm y *ᵥ v ∈ W) (c : ∀ v, e.map ofReal *ᵥ v = 0 → v ∈ W) (v : aux_sym_3583 D.n ℂ) : v ∈ W := by
  obtain ⟨U, -, u, u'⟩ := H.aux_sym_2926 D 3 three_pos dvd_rfl
  let S : Submodule ℝ (aux_sym_5046 D.n ℝ) :=
    { carrier := {A | ∀ v ∈ W, A.map ofReal *ᵥ v ∈ W}
      add_mem' := fun p q v m => by rw [Matrix.map_add _ ofReal_add, add_mulVec]; exact add_mem (p v m) (q v m)
      zero_mem' := fun v _ => by simp
      smul_mem' := fun t A p v m => by
        rw [show (t • A).map ofReal = (t : ℂ) • A.map ofReal from Matrix.ext fun _ _ => ofReal_mul _ _, smul_mulVec]; exact W.smul_mem _ (p v m) }
  have s1 : aux_sym_4713 U ≤ S.comap (L.aux_sym_5248 D.L ℝ) := Submodule.span_le.2 (Set.forall_mem_image.2 fun x m => by
    refine (congrArg (· ∈ S) (L.aux_eq_lem_11692 x)).mpr (Submodule.span_induction (p := fun A _ => aux_sym_4062 A ∈ S) ?_ ?_ (fun A B _ _ p q => ?_)
      (fun t A _ p => ?_) (u' x m))
    · rintro _ ⟨γ, o, rfl⟩ v m
      rw [show (aux_sym_4062 (aux_sym_5088 γ - 1)).map ofReal = aux_sym_364 D γ - 1 from Matrix.ext fun i j => by by_cases i = j <;> simp [aux_sym_4062, aux_sym_5088, aux_sym_364, *], sub_mulVec, one_mulVec]
      exact sub_mem (a γ o v m) m
    · exact (congrArg (· ∈ S) (Matrix.ext fun _ _ => Rat.cast_zero)).mpr S.zero_mem
    · exact (congrArg (· ∈ S) (Matrix.ext fun _ _ => Rat.cast_add _ _)).mpr (S.add_mem p q)
    · exact (congrArg (· ∈ S) (Matrix.ext fun _ _ => Rat.cast_mul _ _)).mpr (S.smul_mem (t : ℝ) p))
  have s2 : ∀ Z, Z ∈ S.comap (L.aux_sym_5248 D.L ℝ) := fun Z => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun l m =>
    aux_sym_3853 l (fun Z v => (Submodule.mem_dualAnnihilator l).1 m _ (by
      rw [← add_sub_cancel (e *ᵥ v) v, mulVec_add]
      refine add_mem (s1 ((Submodule.span_le (p := (aux_sym_4713 U).comap (ad D.L ℝ Z).mulVecLin)).2 (fun y m => aux_decl_380 (V := aux_sym_4713 U) fun t => ?_) (aux_sym_1889.2 v).1))
        fun w _ => c _ ?_
      · rw [← L.aux_sym_8511, ← sub_sub_sub_cancel_right _ _ D.y₀]
        exact sub_mem (u.ge (L.exp_mem_lem_9 _ m)).2 (u.ge m).2
      · erw [← L.complex_eq_lem_106, mulVec_mulVec, ← (AuxNs4467.aux_sym_9789 aux_sym_1889).ad, ← L.eq_of_matrix_lem_759, AuxNs4467.val aux_sym_1889 (zero_mem _) (by rw [sub_zero]; exact AuxNs4467.aux_sym_3535.aux_sym_1028 (aux_sym_1889.2 v).2 Z)]
        rw [L.complex_eq_lem_106, L.aux_eq_zero_lem_1359]; simp)) Z
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun l m => ?_
  obtain ⟨w, h⟩ := rep l
  have t : ∀ a ∈ W, w ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ a = 0 := fun a o => (h a).symm.trans ((Submodule.mem_dualAnnihilator l).1 m a o)
  have := AuxNs4467.aux_sym_407 aux_sym_1889 hy I_ne_zero (W := {w | ∀ a ∈ W, w ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ a = 0}) (fun Z w p a o => by
    rw [L.aux_eq_lem_8861, p _ (L.complex_eq_lem_106 (L := D.L) Z ▸ s2 Z a o), neg_zero]) (fun w p => by
      have := aux_sym_115 fun a => (aux_decl_76 (complex_eq_lem_464 y) w a).trans (p _ (b a))
      simpa [AuxStruct54.aux_sym_68, neg_mulVec, smul_mulVec, add_mulVec, sq, AuxStruct54.aux_sym_905, ← neg_add, ← smul_add] using this) w t
  rw [h, ← add_sub_cancel (e.map ofReal *ᵥ v) v, mulVec_add, dotProduct_add, t _ (c _ (aux_sym_2758 aux_sym_1889 v)), ← aux_decl_76 (AuxNs4467.aux_sym_9789 aux_sym_1889).aux_sym_9261, this]
  simp
variable (B : AuxStruct50 3 k θ)
include B
theorem aux_lem_107 (hx : x ∈ D.X) (i : Fin r) : complexEventuallyNhdsDef_25 D (θ · i) x := aux_sym_5811 H (B.2.2.1 i).1 hx
theorem aux_lem_150 (j : K.aux_sym_733 d k θ θ') (l : aux_sym_9593 K k θ θ' ψ J d.y') (j₂ : K.aux_sym_733 d₂ k θ θ₂) (l₂ : aux_sym_9593 K k θ θ₂ ψ₂ J₂ d₂.y') (s : d₂.σ = d.σ)
    (m : γ ∈ D.aux_sym_5807 3) (e : ψ₂ d₂.y' = aux_sym_47 γ (ψ d.y')) (p : aux_sym_3623 K k θ θ₂ ψ₂ J₂ d₂.y' z (aux_sym_364 D γ *ᵥ ξ)) : ∃ z', aux_sym_3623 K k θ θ' ψ J d.y' z' ξ := by
  obtain ⟨_, b, -⟩ := B.1
  have aux_sym_5026 := aux_sym_2962.K.aux_lem_27576 H.cn m
  have fγ : ∀ u ∈ D.X, D.aux_sym_9256 (aux_sym_364 D γ) u ^ k ≠ 0 ∧ θ (aux_sym_47 γ u) = D.aux_sym_9256 (aux_sym_364 D γ) u ^ k • θ u := fun u o =>
    ⟨pow_ne_zero _ (aux_sym_10665.P.aux_sym_8275 H.cn (aux_lem_7335 m) o).1, funext fun i => (B.2.2.1 i).2 γ m u o⟩
  obtain ⟨β, o, e'⟩ := (b.sep _ d.ok.1 _ d₂.ok.1).1 (of_ring_hom_complex_lem_53 d.σ (aux_lem_5831 (aux_lem_630 (aux_lem_5831 l.aux_sym_187 (MvpolyMatrixNs20.of_complex_lem_712 H.aux_sym_7353 j)))
    (aux_lem_5831 ⟨_, fγ _ l.aux_sym_208⟩ (aux_lem_5831 (e ▸ l₂.aux_sym_187) (s ▸ MvpolyMatrixNs20.of_complex_lem_712 H.aux_sym_7353 j₂)))))
  obtain ⟨a, a1, a2, a3, -, -, aux_sym_6438⟩ := (H.aux_sym_7353 D K d).2.2.2.2.2.2.1
  obtain ⟨n, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩ := MvpolyMatrixNs20.aux_sym_8472 (K := K) H.aux_sym_822 H.aux_sym_7353 d o d.ok.1
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939, -, -, -, u4⟩ := (H.aux_sym_7353 D K a).2.2.2.2.2.2.2.1 n (aux_sym_6544.trans a3.symm)
  obtain ⟨v, v1, v2, v3, -, -, -, aux_sym_5719⟩ := (H.aux_sym_7353 D K u).2.2.2.2.2.2.2.1 d₂ (e'.trans (aux_sym_10939.trans aux_sym_1186).symm)
  have j₃ : K.aux_sym_733 v k θ' θ₂ := fun i => aux_sym_5719 _ _ _ _ (u4 _ _ _ _ ((aux_sym_6438 _ _ _).1 (j i)) (MvpolyMatrixNs20.aux_lem_11087 H.aux_sym_7353 (aux_sym_9071 k _ (aux_lem_107 H B (e' ▸ d₂.ok.1) i))
    (fun _ => MvpolyMatrixNs20.aux_lem_12434 H.cn (B.2.2.1 i) o) fun _ _ => rfl)) (j₂ i)
  obtain ⟨t, q⟩ := (H.aux_sym_7353 D K v).2.2.2.2.2.2.2.2.1 (by rw [v1, u1, a1, n1, s]; exact RingEquiv.ext d.σ.apply_symm_apply)
  obtain ⟨z', rfl⟩ := (H.aux_sym_7353 D K v).2.1.2 z
  rw [v2, aux_sym_8753, a2, v3] at t q
  have T : Tendsto (aux_sym_192 D v.h) (𝓝[D.X] d.y') (𝓝[D.X] d₂.y') := fun O o =>
    ((H.aux_sym_822 D K _ v.ok.2.2.1 _ l.m _ t).2.1 O o).curry.self_of_nhds.mono fun _ c => (c v.ok.2.2.1).2
  obtain ⟨O, aux_sym_9003, aux_sym_6212⟩ := (H.aux_sym_6886 D K 3 k r θ three_pos dvd_rfl B _ l₂.aux_sym_208).2.1
  refine ⟨z', fun i => ?_⟩
  filter_upwards [l.aux_sym_3679 H, T.eventually l₂.e, T.eventually (p i), eventually_all.2 fun i => ((q _ _ _).1 (j₃ i)).2,
    ((q _ _ _).1 (aux_lem_26324 H (j₃ i))).2, T (l₂.aux_decl_25 H aux_sym_9003), l.aux_decl_25 H (tendsto_nhds_lem_196 aux_sym_5026 l.aux_sym_208 (e ▸ aux_sym_9003 :))] with y aux_sym_2778 y2 h_step_28263 aux_sym_9215 h_step_20990 h_step_31393 h_step_34923
  have c : θ' y = (K.lam v ^ k * J₂ (aux_sym_192 D v.h y) ^ k / D.aux_sym_9256 v.h y ^ k) • θ (ψ₂ (aux_sym_192 D v.h y)) := funext fun i => (aux_sym_9215 i).trans (by
    simp only [aux_decl_659, Pi.smul_apply, smul_eq_mul, y2.2]; ring)
  have n := b.model.ne _ aux_sym_2778.aux_sym_208
  have h := (aux_sym_2778.e.self_of_nhdsWithin aux_sym_2778.m).2
  have r : ψ₂ (aux_sym_192 D v.h y) = aux_sym_47 γ (ψ y) :=
    aux_sym_6212 _ h_step_31393 _ h_step_34923 (aux_lem_5831 (of_complex_lem_587 (h ▸ smul_ne_zero (pow_ne_zero k aux_sym_2778.n) n) c) (aux_lem_5831 (aux_lem_630 aux_sym_2778.aux_sym_187) ⟨_, fγ _ aux_sym_2778.aux_sym_208⟩))
  rw [r, (fγ _ aux_sym_2778.aux_sym_208).2, h, smul_smul] at c
  have w := ((nhds_lem_13 (K := K) (k := k) (z := (0, ξ)) (eventually_mem_nhdsWithin.mono fun _ m' => (congrFun (aux_sym_2962.K.aux_eq_lem_1690 γ) _).symm.trans
    (MvpolyMatrixNs20.aux_lem_12434 H.cn (B.2.2.1 i) m m'))).self_of_nhdsWithin aux_sym_2778.aux_sym_208).symm.trans (aux_eq_lem_9731 H aux_sym_5026 aux_sym_2778.aux_sym_208 (aux_lem_107 H B (aux_sym_5026.2 _ aux_sym_2778.aux_sym_208) i))
  rw [← aux_eq_lem_10805, ← aux_sym_2962.K.aux_eq_lem_1690] at w
  rw [h_step_20990, aux_decl_220, smul_left_injective ℂ n c, w]
  simp only [aux_decl_659, Pi.smul_apply, smul_eq_mul, h_step_28263, aux_decl_220, r, aux_sym_10665.aux_sym_120]
  rw [mul_assoc, mul_div_cancel₀ _ (fγ _ aux_sym_2778.aux_sym_208).1]
  ring
theorem AuxStruct26.aux_decl_157 (p : AuxStruct26 K k θ (ψ d.y') ξ d.σ) (j : K.aux_sym_733 d k θ θ') (l : aux_sym_9593 K k θ θ' ψ J d.y') : ∃ z, aux_sym_3623 K k θ θ' ψ J d.y' z ξ :=
  let ⟨_, _, _, _, _, a, b, c, e, q⟩ := p
  aux_lem_150 H B j l b c a (one_mem _) (e.trans (aux_sym_10665.P.aux_sym_324 _).symm) (by rwa [show aux_sym_364 D 1 = 1 from L.aux_eq_lem_9070, one_mulVec])
variable (S : ringHomComplexDef_48 d.σ θ)
include S
theorem aux_sym_8751 (hx : x ∈ D.X) : ∃ (c : aux_sym_8668 D) (θ' : _) (ψ : _) (J : _), c.σ = d.σ ∧ K.aux_sym_733 c k θ θ' ∧ aux_sym_9593 K k θ θ' ψ J c.y' ∧ ψ c.y' = x := by
  obtain ⟨y, hy, p⟩ := (S x hx).2
  obtain ⟨t, t', -⟩ := ((H.ch D).1 y hy).2 _ d.ok.1
  obtain ⟨a, a1, rfl, a3, -⟩ := (H.aux_sym_7353 D K d).2.2.2.2.2.2.2.2.2 _ ((H.aux_sym_1524 D).1 _ (((H.aux_sym_1524 D).2.2 y hy).2.1 _ t)) y hy _ t'
  obtain ⟨c, c1, c2, -⟩ := (H.aux_sym_7353 D K a).2.2.2.2.2.2.2.1 d a3.symm
  replace c1 : c.σ = d.σ := by rw [c1, a1]; rfl
  rw [← c1] at p S
  obtain ⟨_, _, _, q⟩ := aux_sym_3986 (K := K) H B (mul_one k).symm three_pos dvd_rfl B S hx (c2 ▸ p)
  exact ⟨c, _, _, _, c1, q⟩
theorem aux_sym_1704 (hx : x ∈ D.X) (hy : y ∈ D.X) : AuxStruct26 K k θ x ξ d.σ → AuxStruct26 K k θ y ξ d.σ := by
  refine isPreconnected_connectedComponentIn.induction₂' (fun x y => AuxStruct26 K k θ x ξ d.σ → AuxStruct26 K k θ y ξ d.σ) (fun x hx => ?_)
    (fun _ _ _ _ _ _ p q => q ∘ p) hx hy
  obtain ⟨c, θ', ψ, J, s, j, l, rfl⟩ := aux_sym_8751 (K := K) H B S hx
  rw [← s] at S ⊢
  obtain ⟨⟨𝒢, -, g2, aux_sym_8244⟩, -⟩ := H.aux_sym_4960 D K _ _ _ B
  obtain ⟨G, aux_sym_10718, aux_sym_1654⟩ := aux_sym_8244 _ c.ok.1
  choose G' aux_sym_4651 using fun a b => (H.aux_sym_3724 D K _ _ _ c.ok.1 ((H.pf D K _ _ _ B _ c.ok.1 _).2 _ (g2 G aux_sym_10718) a b)).1 c rfl
  have h := fun a b => (H.it D _).2.1 _ l.m (aux_sym_10603 H (aux_sym_4651 a b)).2.1
  have n : ∀ᶠ x in 𝓝[D.X] c.y', (of fun a b => G' a b x).det ≠ 0 := ((continuous_id.matrix_det.tendsto _).comp (tendsto_pi_nhds.2 fun a =>
    tendsto_pi_nhds.2 fun b => (h a b).1)).eventually_ne fun z => aux_sym_1654 ((map_eq_zero (c.σ : ℂ →+* ℂ)).1 (by
      rw [RingHom.map_det, show (c.σ : ℂ →+* ℂ).mapMatrix _ = c.s ^ (k * G.1) • of fun a b => G' a b c.y' from Matrix.ext fun a b =>
        ((H.aux_sym_7353 D K c).2.2.2.1 _ _ _ (aux_sym_4651 a b)).2.2.1, det_smul]
      exact mul_eq_zero_of_right _ z))
  obtain ⟨O, o, aux_sym_9003, aux_sym_6212, aux_sym_2337⟩ := aux_sym_5 H l.m (((l.aux_sym_3679 H).and n).and ((eventually_all.2 fun i => ((H.it D _).2.1 _ l.m (aux_sym_10603 H (j i)).2.1).2.1).and
    (eventually_all.2 fun a => eventually_all.2 fun b => (h a b).2.1)))
  have t : ∀ x ∈ O, ∀ y ∈ O, ∀ z, aux_sym_3623 K k θ θ' ψ J x z ξ → aux_sym_3623 K k θ θ' ψ J y z ξ := fun x m y m' z p i =>
    mem_of_superset (aux_sym_9003 y m').2 ((H.it D _).2.2 _ _ aux_sym_9003 aux_sym_6212 (fun u v => ⟨aux_lem_740 H (aux_sym_9003 u v).1 ((o v).2.1 i),
      (o v).1.1.aux_sym_5811 (aux_lem_740 H (o v).1.1.aux_sym_208 (aux_lem_107 H B (o v).1.1.aux_sym_208 i))⟩) x m (p i))
  filter_upwards [l.aux_sym_10587 (l.inj (aux_lem_107 H B hx) ((aux_sym_7531 H three_pos dvd_rfl B c.ok.1).aux_sym_4629 H j)) (P := fun p => ∃ u ∈ O, p.2 = K.cd (ψ u))
    (((aux_sym_8597 l.m 1).eventually (aux_sym_9003 _ aux_sym_2337).2).mono fun p m => ⟨_, m, rfl⟩), self_mem_nhdsWithin] with x ⟨u, m, e⟩ hx
  obtain rfl : x = ψ u := (K.bij.2 x hx).2.1.symm.trans ((congrArg K.pt e).trans (K.bij.2 _ (o m).1.1.aux_sym_208).2.1)
  obtain ⟨y, hy, p⟩ := (S _ hx).2
  obtain ⟨a, a1, -, rfl, a2, -⟩ := (H.sp D K _ _ _ B c _ _ _ (fun x => of fun a b => G' a b x) _ (g2 G aux_sym_10718) j aux_sym_4651 aux_sym_9003 aux_sym_6212 aux_sym_2337
    (fun x v => (o v).2) u m).2 y hy (o m).1.2 (aux_lem_630 (aux_lem_5831 p (o m).1.1.aux_sym_187))
  exact ⟨fun q => (q.aux_decl_157 H B j l).elim fun z q => ⟨a, _, _, _, z, a1, a2, (o m).1.1, rfl, t _ aux_sym_2337 _ m z q⟩,
    fun q => (AuxStruct26.aux_decl_157 H B (a1 ▸ q) a2 (o m).1.1).elim fun z q => ⟨c, _, _, _, z, rfl, j, l, rfl, t _ m _ aux_sym_2337 z q⟩⟩
theorem all (aux_sym_1889 : submoduleDef_111 D e) (hy : y ∈ D.X) (hx : x ∈ D.X) (h : ∀ v, AuxStruct26 K k θ x (D.pm y *ᵥ v) d.σ) (j : K.aux_sym_733 d k θ θ')
    (l : aux_sym_9593 K k θ θ' ψ J d.y') (ξ : aux_sym_3583 D.n ℂ) : ∃ z, aux_sym_3623 K k θ θ' ψ J d.y' z ξ := by
  have z0 : ∀ ξ, e.map ofReal *ᵥ ξ = 0 → ∃ z, aux_sym_3623 K k θ θ' ψ J d.y' z ξ := fun ξ u => ⟨(0, ξ), fun i => .of_forall fun y => by
    simp only [aux_decl_220, aux_sym_9604, aux_sym_3308, aux_sym_1489 aux_sym_1889 u, map_zero, mul_zero]⟩
  refine aux_decl_192 H aux_sym_1889 hy (W := .ofLinearComb {ξ | ∃ z, aux_sym_3623 K k θ θ' ψ J d.y' z ξ} ⟨0, z0 0 (mulVec_zero _)⟩ ?_) (fun γ m v ⟨z, p⟩ => ?_)
    (fun v => (aux_sym_1704 H B S hx l.aux_sym_208 (h v)).aux_decl_157 H B j l) z0 ξ
  · rintro u ⟨z, p⟩ v ⟨z', q⟩ a b
    have := fun f z z' y => (eq_of_complex_lem_557 (K := K) (k := k) (f := f) (z := z) (z' := b • z' + 0) (y := y) H a).trans (congrArg _ (eq_of_complex_lem_557 H b))
    refine ⟨a • z + (b • z' + 0), fun i => ((p i).and (q i)).mono fun y m => ?_⟩
    rw [this, aux_decl_220, show ((0, a • u + b • v) : ℂ × _) = a • (0, u) + (b • (0, v) + 0) by simp, this, m.1, m.2]
    simp only [aux_decl_220, aux_sym_9604, aux_sym_3308, show ∀ p, K.V 0 p = 0 from aux_sym_1489 aux_sym_1889 (mulVec_zero _), map_zero]
    ring
  · obtain ⟨_, _, _, _, _, a, b, c, e, q⟩ := aux_sym_1704 H B S l.aux_sym_208 (aux_sym_298.aux_sym_9507.aux_sym_9938 (aux_lem_7335 (inv_mem m)) l.aux_sym_208) ⟨d, _, _, _, z, rfl, j, l, rfl, p⟩
    exact aux_lem_150 H B j l b c a (inv_mem m) e (by rwa [mulVec_mulVec, show aux_sym_364 D _ * aux_sym_364 D _ = 1 from (L.aux_eq_lem_10532 γ).2, one_mulVec])
end

end aux_sym_4729.aux_sym_6445.AuxStruct4
