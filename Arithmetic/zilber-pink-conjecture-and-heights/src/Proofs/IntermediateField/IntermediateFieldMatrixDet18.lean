import Proofs.IntermediateField.IntermediateFieldMvpolyPoly158
import Proofs.Matrix.MatrixFinrankSubmodule45
import Proofs.IntermediateField.IntermediateFieldMatrixIdealMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_9823.aux_sym_10149
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_3000 aux_sym_6671.L
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_6058 aux_sym_3395 aux_decl_38 aux_sym_79 AuxNs104)
open aux_sym_2902 (AuxNs6696 aux_sym_41 aux_sym_7848 aux_eq_lem_308 aux_lem_10617 aux_sym_3133 aux_lem_25729 aux_eq_lem_8362 aux_iff_lem_1224 aux_iff_lem_888 aux_eq_lem_11842 aux_eq_lem_885 aux_lem_8156)

section
variable {n p M N d d' : ℕ} {α β X Y : aux_sym_5046 n ℚ} {A B : aux_sym_5046 n ℤ} {u u' w : ℕ → aux_sym_5046 n ℤ}
theorem aux_lem_14416 (h : aux_sym_2711 N A B) : Eqv p N (aux_sym_3395 A) (aux_sym_3395 B) := by
  choose Z e using h
  refine ⟨0, of Z, Matrix.ext fun i j => ?_⟩
  simpa using congrArg (Int.cast : ℤ → ℚ) (e i j)
theorem aux_lem_10507 (h : Eqv p (N * d * d') X Y) (b : aux_sym_3395 B = (d : ℚ) • β) (a : aux_sym_3395 A = (d' : ℚ) • α) : Eqv p N (β * X * α) (β * Y * α) :=
  let ⟨k, Z, e⟩ := h
  ⟨k, B * Z * A, by
    rw [← sub_mul, ← mul_sub, ← smul_mul_assoc, ← mul_smul_comm, e, aux_eq_lem_7136, aux_eq_lem_7136, a, b]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Nat.cast_mul, mul_assoc, mul_comm (d' : ℚ)]⟩
theorem aux_eq_lem_11537 (h : Eqv p N X (aux_sym_3395 A)) : ∃ k B, aux_sym_3395 B = ((p ^ k : ℕ) : ℚ) • X :=
  let ⟨k, Z, e⟩ := h
  ⟨k, (p : ℤ) ^ k • A + (N : ℤ) • Z, by
    rw [show aux_sym_3395 (_ + _) = aux_sym_3395 _ + aux_sym_3395 _ from map_add (Int.castRingHom ℚ).mapMatrix _ _, aux_sym_7850, aux_sym_7850]
    push_cast
    linear_combination (norm := module) -e⟩
theorem aux_eq_lem_247 (c : AuxNs6696 u') (c' : AuxNs6696 w) (i : aux_sym_41 u * aux_sym_41 u' = 1) (e : aux_sym_41 w * aux_sym_7848 α = aux_sym_7848 β * aux_sym_41 u) (a : aux_sym_3395 A = (d : ℚ) • α) :
    ∃ B, aux_sym_3395 B = (d : ℚ) • β := (aux_eq_lem_8362 ((c'.mul (.const A)).mul c) (by
  rw [aux_eq_lem_308, aux_eq_lem_308, aux_lem_10617, show aux_sym_2902.aux_sym_3395 A = _ from a, map_smul, map_smul, mul_smul_comm, e, smul_mul_assoc, mul_assoc, i, mul_one])).imp
    fun _ => Eq.symm
theorem aux_lem_4080 (c : AuxNs6696 u) (c' : AuxNs6696 w) (e : aux_sym_41 w * aux_sym_7848 α = aux_sym_7848 β * aux_sym_41 u) (a : aux_sym_3395 A = (d : ℚ) • α) (b : aux_sym_3395 B = (d : ℚ) • β) (o : 0 < N) :
    aux_sym_2711 N (w N * A) (B * u N) := (aux_iff_lem_1224 (c'.mul (.const A)) ((AuxNs6696.const B).mul c)).2 (by
  rw [aux_eq_lem_308, aux_eq_lem_308, aux_lem_10617, aux_lem_10617, show aux_sym_2902.aux_sym_3395 A = _ from a, show aux_sym_2902.aux_sym_3395 B = _ from b, map_smul, map_smul, mul_smul_comm, e, smul_mul_assoc]) N o
end
variable {D : AuxStruct54} {C : D.AuxNs171} {p M N d : ℕ} {α β δ : aux_sym_5046 D.n ℚ} {u w : ℕ → aux_sym_5046 D.n ℤ} {σ : ℂ ≃+* ℂ} {y y' z : aux_sym_3583 D.n ℝ} {v : aux_sym_360 p}
theorem aux_sym_6375 (m : C.AuxNs1714 σ y y' u) : AuxNs6696 u := (C.wf _ _ _ _ m).2.2.2.1
theorem aux_lem_4047 (m : C.AuxNs1714 σ y y' u) : ∃ u', C.AuxNs1714 σ.symm y' y u' ∧ aux_sym_41 u * aux_sym_41 u' = 1 :=
  let ⟨u', a, b⟩ := C.inv _ _ _ _ m
  ⟨u', a, mul_eq_one_comm.1 ((aux_eq_lem_308 u' u).symm.trans ((aux_sym_3133 b).trans aux_lem_25729))⟩
theorem aux_sym_8784 (fn : auxDef_5492) (h : aux_sym_10430 D D d α) (m : C.AuxNs1714 σ y y' u) (m' : C.AuxNs1714 σ (aux_sym_79 α y) z w) :
    ∃ β, aux_sym_10430 D D d β ∧ aux_sym_41 w * aux_sym_7848 α = aux_sym_7848 β * aux_sym_41 u ∧ z = aux_sym_79 β y' := by
  obtain ⟨β, b, l, e⟩ := fn D D C C σ α y y' z u w h.2.1 m m'
  obtain ⟨β', b', l', -⟩ := fn D D C C σ α⁻¹ _ z y' w u (aux_lem_33225 h).2.1 m' (show C.AuxNs1714 σ (aux_sym_79 α⁻¹ (aux_sym_79 α y)) y' u by
    rwa [← aux_lem_12298, aux_eq_lem_14076 h, aux_lem_7875])
  rw [aux_iff_lem_888 (aux_sym_6375 m) (aux_sym_6375 m')] at l
  rw [aux_iff_lem_888 (aux_sym_6375 m') (aux_sym_6375 m)] at l'
  obtain ⟨u', a, i⟩ := aux_lem_4047 m
  obtain ⟨w', a', i'⟩ := aux_lem_4047 m'
  have r : β * β' = 1 := aux_lem_8156 (by
    rw [aux_eq_lem_11842, aux_eq_lem_885, ← mul_one (aux_sym_7848 β'), ← i', ← mul_assoc (aux_sym_7848 β'), ← l', ← mul_assoc, ← mul_assoc, ← l, mul_assoc (aux_sym_41 w), ← aux_eq_lem_11842,
      aux_eq_lem_8832 h, aux_eq_lem_885, mul_one])
  obtain rfl := inv_eq_right_inv r
  obtain ⟨o, -, -, -, ⟨_, s⟩, _, t⟩ := aux_iff_lem_2089.1 h
  exact ⟨β, aux_iff_lem_2089.2 ⟨o, r, b, b', aux_eq_lem_247 (aux_sym_6375 a) (aux_sym_6375 m') i l s, aux_eq_lem_247 (aux_sym_6375 a') (aux_sym_6375 m) i' l' t⟩, l, e⟩
theorem aux_lem_3658 (h : aux_sym_10430 D D d α) (h' : aux_sym_10430 D D d β) (c : AuxNs6696 u) (c' : AuxNs6696 w) (e : aux_sym_41 w * aux_sym_7848 α = aux_sym_7848 β * aux_sym_41 u) (o : 0 < N) :
    Eqv p N (β * aux_sym_3395 (u (N * d * d)) * α⁻¹) (aux_sym_3395 (w N)) := by
  obtain ⟨d0, -, -, -, ⟨A, a⟩, A', a'⟩ := aux_iff_lem_2089.1 h
  obtain ⟨B, b⟩ := (aux_iff_lem_2089.1 h').2.2.2.2.1
  have n : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  have q := mul_pos (mul_pos o d0) d0
  have := aux_lem_10507 (aux_lem_14416 (p := p) (aux_lem_4080 c c' e a b q)) (β := (d : ℚ)⁻¹ • 1) (aux_sym_1308.trans (smul_inv_smul₀ n _).symm) a'
  rw [aux_eq_lem_7136, aux_eq_lem_7136, a, b] at this
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, inv_smul_smul₀ n, smul_inv_smul₀ n, mul_assoc _ α, aux_eq_lem_8832 h, mul_one] at this
  exact aux_lem_5075 (aux_lem_4045 (aux_lem_14416 (c' _ _ q ⟨_, mul_assoc ..⟩)) this)
theorem aux_lem_9974 (hp : p.Prime) (h : aux_sym_10430 D D d α) {k : ℕ} {A} (a : aux_sym_3395 A = ((p ^ k : ℕ) : ℚ) • α) : ∃ j, aux_sym_10430 D D (p ^ j) α := by
  obtain ⟨-, h1, h2, h3, -⟩ := aux_iff_lem_2089.1 h
  have e := congrArg det (L.aux_sym_10576.aux_sym_9261 h2.1 h1)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (det_ne_zero_lem_7 D.mem)] at e
  obtain ⟨s, t⟩ : ∃ s : ℤ, s = α.det := (mul_self_eq_one_iff.1 e).elim (⟨1, by simp [·]⟩) (⟨-1, by simp [·]⟩)
  refine ⟨k + k * (D.n - 1), aux_iff_lem_2089.2 ⟨pow_pos hp.pos _, h1, h2, h3, ⟨(p : ℤ) ^ (k * (D.n - 1)) • A, ?_⟩, ((p : ℤ) ^ k * s) • A.adjugate, ?_⟩⟩
  · rw [aux_sym_7850, a, smul_smul]; congr 1; push_cast; ring
  · rw [aux_sym_7850, show aux_sym_3395 A.adjugate = (aux_sym_3395 A).adjugate from (Int.castRingHom ℚ).map_adjugate A, a, adjugate_smul,
      inv_eq_left_inv (B := α.det • α.adjugate) (by rw [smul_mul_assoc, adjugate_mul, smul_smul, e, one_smul]), smul_smul, smul_smul, ← t]
    congr 1; push_cast; rw [Fintype.card_fin]; ring
theorem complex_of_subring_lem {S : Subring ℂ} (h : aux_sym_10430 D D d α) : AuxNs133 S ((d : ℂ) • aux_decl_38 α) := fun i j => by
  obtain ⟨A, e⟩ := (aux_iff_lem_2089.1 h).2.2.2.2.1
  have := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j)
  simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this ⊢
  exact this ▸ intCast_mem S _
theorem of_prime_coprime_lem_4 (hp : p.Prime) (v : aux_sym_360 p) (c : d.Coprime p) (h : aux_sym_10430 D D d α) (h' : aux_sym_10430 D D d β) (k : aux_sym_10430 D D p δ) {A}
    (e : Eqv p M (α * δ * β) (aux_sym_3395 A)) : aux_sym_10430 D D p (α * δ * β) := by
  obtain ⟨_, _, a⟩ := aux_eq_lem_11537 e
  obtain ⟨j, b⟩ := aux_lem_9974 hp (aux_lem_5129 (aux_lem_5129 h k) h') a
  have r : ∀ {α β δ}, aux_sym_10430 D D d α → aux_sym_10430 D D d β → aux_sym_10430 D D p δ → AuxNs133 v.V.toSubring ((p : ℂ) • aux_decl_38 (α * δ * β)) := fun h h' k => by
    rw [aux_eq_lem_12289, aux_eq_lem_12289, ← smul_mul_assoc, ← mul_smul_comm]
    exact (((of_prime_coprime_lem_5 hp c h).mul (complex_of_subring_lem k)).mul (of_prime_coprime_lem_5 hp c h')).le aux_le_lem_4959
  obtain ⟨-, h1, h2, h3, -⟩ := aux_iff_lem_2089.1 b
  exact aux_iff_lem_2089.2 ⟨hp.pos, h1, h2, h3, aux_lem_2171 hp b (r h h' k), aux_lem_2171 hp (aux_lem_33225 b) (by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← mul_assoc]; exact r (aux_lem_33225 h') (aux_lem_33225 h) (aux_lem_33225 k))⟩
open IntermediateField in
theorem aux_sym_35 (aux_sym_3939 : AuxNs3461) (K : aux_sym_6424) (f : FiniteDimensional ℚ K) {ζ : ℂ} (a : IsAlgebraic ℚ ζ) :
    aux_sym_298 fun p v => ∀ σ, aux_sym_3981 v.V p σ → σ ζ = ζ ∧ ∀ a ∈ K, σ a = a :=
  have := adjoin.finiteDimensional a.isIntegral
  of_prime_lem_42 (aux_lem_18178 (aux_lem_12906 (ℚ⟮ζ⟯ ⊔ K) inferInstance) (aux_lem_27277 (aux_sym_3939.1 _ inferInstance))) fun _ _ _ h σ s =>
    ⟨h.2 σ (.inr ⟨h.1, s⟩) _ (le_sup_left (b := K) (mem_adjoin_simple_self ℚ ζ)), fun _ m => h.2 σ (.inr ⟨h.1, s⟩) _ (le_sup_right (b := K) m)⟩
variable {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412}
theorem aux_sym_1398 (m : T.aux_sym_6412) (x : T.X) : ∃ i, T.ev x (m.z i) ≠ 0 := by
  obtain ⟨I, h, -⟩ := m.aux_sym_8220 x
  exact ⟨_, left_ne_zero_of_mul (map_mul (T.ev x) _ _ ▸ h)⟩
theorem aux_sym_7313 (is : Is o 1 C M m) {x x'} (h : aux_sym_9078.F.AuxNs39 D.X (C.θ M) σ (o.pr x) (o.pr x')) :
    ∃ t, ∀ i, t * T.ev x' (m.z i) = σ (T.ev x (m.z i)) := by
  obtain ⟨a, e, k, -⟩ := is.aux_sym_7313
  obtain ⟨s, b⟩ := k x
  obtain ⟨s', b'⟩ := k x'
  obtain ⟨t, t0, r⟩ := h.2.2
  obtain ⟨i, n⟩ := aux_sym_1398 m x'
  have := left_ne_zero_of_mul (b' i ▸ n)
  refine ⟨σ s / (s' * t ^ (a + 1)), fun i => ?_⟩
  rw [b, b', aux_lem_7875, aux_lem_7875, r, map_mul, map_prod]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp
theorem aux_eq_lem_1336 (o : AuxNs895 T D) (g : T.G) : o.mat g⁻¹ = (o.mat g)⁻¹ := (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm

theorem aux_sym_1032 : auxDef_2633 := fun _ fn cn ex aux_sym_3939 aux_sym_3081 aux_sym_1168 D C M T o m M0 aux_sym_7414 is c 𝔱 b r => by
  obtain ⟨K, f, k⟩ := aux_sym_3081 D C c M (aux_sym_1168 D c 𝔱 b).1 M0 aux_sym_7414
  refine of_prime_lem_42 (aux_lem_18178 (aux_lem_18178 (aux_sym_35 aux_sym_3939 K f (C.base M M0 aux_sym_7414).2) (aux_lt_lem_747 M)) (aux_lem_18178 r.1.2 (cn D c 𝔱 M b M0 aux_sym_7414)))
    fun p v hp ⟨⟨fx, aux_sym_7269⟩, rc, hh⟩ δ η x d ty e aux_sym_5026 co h pt => ?_
  obtain ⟨σ, s⟩ := ex p v.V hp v.lt
  obtain ⟨u, mu⟩ := (k σ (fx σ s).2).2.1
  obtain ⟨a, a'⟩ := C.ex M σ M0 aux_sym_7414 (fx σ s).1
  obtain ⟨z, w, aux_sym_4542, g⟩ := a _ (h.2.1.2 c b.1.1)
  obtain ⟨β, h', l, rfl⟩ := aux_sym_8784 fn h mu aux_sym_4542
  obtain ⟨η', rfl⟩ := (o.inj.2 β).2 ⟨d, h'⟩
  have q := ((rc (M * d * d) 0 (((Nat.coprime_of_lt_prime M0.ne' aux_sym_7269 hp).symm.mul_left co).mul_left co)).2 _ ty σ u s mu).1
  rw [pow_zero, mul_one] at q
  have q := aux_lem_4045 (aux_lem_4045 (aux_lem_10507 q (aux_iff_lem_2089.1 h').2.2.2.2.1.choose_spec (aux_iff_lem_2089.1 h).2.2.2.2.2.choose_spec)
    (aux_lem_3658 h h' (aux_sym_6375 mu) (aux_sym_6375 aux_sym_4542) l M0)) (aux_lem_14416 g)
  obtain ⟨t, ht⟩ := aux_sym_7313 (σ := σ) is (x := η • x) (x' := η' • x) (by rw [o.eqv, o.eqv, e]; exact a' _ _ _ aux_sym_4542 g)
  refine ⟨η', h', ?_, pt, t, fun i => ht i ▸ s _ (pt.1 i) ?_⟩
  · rw [map_mul, map_mul, aux_eq_lem_1336]
    exact ⟨of_prime_coprime_lem_4 hp v co h' (aux_lem_33225 h) (hh _ ty).1.1 q, aux_sym_1308 ▸ q, d, _, _, co, h, h', by rw [mul_assoc, aux_eq_lem_14076 h, mul_one]⟩
  · have := m.aux_lem_29301 aux_sym_5026 (T.ρ η⁻¹ (m.z i))
    rwa [← T.aux_sym_2867 η, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply] at this

end aux_sym_6671.aux_sym_9823.aux_sym_10149
