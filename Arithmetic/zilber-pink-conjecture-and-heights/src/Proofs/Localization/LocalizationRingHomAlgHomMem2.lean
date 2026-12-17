import Proofs.Polynomial.PolyMatrixRingHom11

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.aux_sym_5471
open aux_sym_6671.AuxNs6498 aux_sym_1752 Subring
open aux_sym_4702 (aux_sym_6157 AuxNs895 Is)
open aux_sym_4702.aux_sym_6157 (aux_injective_lem_259 aux_eq_lem_9955 aux_eq_lem_303 aux_eq_lem_12397 aux_eq_lem_28 aux_lem_10103 aux_lem_17953 aux_lem_8148 alg_hom_lem_50 coeff_lem_24 aux_eq_lem_15515 eval_eq_lem_118 aux_lem_25856 aux_eq_lem_11073 aux_sym_4831)
open aux_sym_7961 (Val)
open aux_sym_7922 (AuxNs5727)
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {ε : m.κ ≃ Fin (C.r 3)} {W : aux_sym_1752 D C s K}
  {ψ : W.F ≃+* T.F} {f f' z : T.R} {j j' M : ℕ} {g : T.G} {x : T.X} {a b : W.F} {i : Fin (C.r 3)} {e : T.R →+* W.F}
  {V : ValuationSubring ℂ} {A : Subgroup T.G} {y : aux_sym_3583 D.n ℝ}

theorem aux_mem_lem_2020 (o : AuxNs895 T D) (x : T.X) : o.pr x ∈ D.X := o.im.1 ▸ ⟨x, rfl⟩
theorem aux_lem_10893 (o : AuxNs895 T D) (k : y ∈ D.X) : ∃ x, o.pr x = y := ⟨_, (o.sc y k).1⟩
theorem eq_of_complex_lem_887 (o : AuxNs895 T D) (c : ℂˣ) (x : T.X) : o.pr (c • x) = o.pr x := ((o.im.2 _ _).2 ⟨c, rfl⟩).symm
theorem aux_sym_4764 {k : m.κ} (o : AuxNs895 T D) (n : T.ev x (m.z k) ≠ 0) : ∃ x', o.pr x' = o.pr x ∧ T.ev x' (m.z k) = 1 :=
  ⟨(Units.mk0 _ n)⁻¹ • x, eq_of_complex_lem_887 o _ _, by rw [aux_sym_4702.aux_sym_6157.aux_sym_6412.aux_sym_4673]; simp [n]⟩
variable (t : aux_sym_5232 o m ε W ψ)
include t
theorem aux_sym_5321 {c : ℂ} (d : T.aux_sym_235 j f) (d' : T.aux_sym_235 j f') (n : T.ev x f' ≠ 0) (u : T.φ (ψ a) * T.ι f' = T.ι f)
    (v : c * T.ev x f' = T.ev x f) : W.aux_sym_9184 (o.pr x) a c := (t.ev _ _ _).2 ⟨j, f, aux_mem_lem_2268 _, f', aux_mem_lem_2268 _, d, d', n, u, v⟩
theorem aux_sym_3240 : ∃ c : ℂ, ∀ y ∈ D.X, c ≠ 0 ∧ ∀ l, T.ev (o.sec y) (m.z (ε.symm l)) = c * C.θ 3 y l :=
  let ⟨c, h⟩ := t.is.2.1.2
  ⟨c, fun y k => ⟨let ⟨i, n⟩ := m.aux_sym_1398 (o.sec y); left_ne_zero_of_mul (h y k i ▸ n), fun l => by rw [h y k, ε.apply_symm_apply]⟩⟩
theorem aux_sym_378 (x : T.X) : ∃ c : ℂ, c ≠ 0 ∧ ∀ l, T.ev x (m.z (ε.symm l)) = c * C.θ 3 (o.pr x) l := by
  obtain ⟨c, h⟩ := aux_sym_3240 t
  obtain ⟨u, r⟩ := (o.im.2 _ _).1 (o.sc _ (aux_mem_lem_2020 o x)).1
  have h := h _ (aux_mem_lem_2020 o x)
  exact ⟨u * c, mul_ne_zero u.ne_zero h.1, fun l => by rw [mul_assoc, ← h.2, ← aux_sym_4702.aux_sym_6157.aux_sym_6412.aux_sym_4673, ← r]⟩
theorem aux_iff_lem_1296 : T.ev x (m.z (ε.symm i)) ≠ 0 ↔ C.θ 3 (o.pr x) i ≠ 0 := let ⟨_, n, h⟩ := aux_sym_378 t x; by simp [h, n]
theorem aux_lem_9131 (h : aux_sym_1348 ψ (m.z (ε.symm i)) e) (n : T.ev x (m.z (ε.symm i)) ≠ 0) (d : T.aux_sym_235 j f) :
    W.aux_sym_9184 (o.pr x) (e f) (T.ev x f / T.ev x (m.z (ε.symm i)) ^ j) :=
  aux_sym_5321 t d (aux_lem_20373 (m.aux_sym_7014 _) j) (by rw [map_pow]; exact pow_ne_zero _ n) ((congrArg _ (map_pow T.ι _ j)).trans ((h.iff d).2 rfl))
    (by rw [map_pow, div_mul_cancel₀ _ (pow_ne_zero _ n)])
theorem aux_lem_9956 (h : aux_sym_1348 ψ (m.z (ε.symm i)) e) (n : T.ev x (m.z (ε.symm i)) = 1) (f : T.R) : W.aux_sym_9184 (o.pr x) (e f) (T.ev x f) := by
  obtain ⟨N, c, u, rfl⟩ := T.aux_sym_8744 f
  rw [map_sum, map_sum]
  exact aux_lem_26996 (aux_mem_lem_2020 o x) _ fun j _ => by simpa only [n, one_pow, div_one] using aux_lem_9131 t h (n.trans_ne one_ne_zero) (u j)
theorem aux_lem_20389 (n : W.ζ 1 i ≠ 0) (u : ∀ l, W.f i l ∈ W.L (o.pr x)) : T.ev x (m.z (ε.symm i)) ≠ 0 := by
  obtain ⟨k, r⟩ := m.aux_sym_1398 x
  obtain ⟨j, p, -, q, -, -, -, q0, w, -⟩ := (t.ev x _ _).1 (aux_lem_15961 (aux_mem_lem_2020 o x) ⟨_, u (ε k)⟩)
  rw [aux_sym_5926 t, ε.symm_apply_apply, div_mul_eq_mul_div, div_eq_iff (aux_ne_zero_lem_883 ((aux_lem_10239 t).1 n)), ← map_mul, ← map_mul] at w
  have := mul_ne_zero r q0
  rw [← map_mul, aux_injective_lem_259 w, map_mul] at this
  exact right_ne_zero_of_mul this
theorem of_complex_lem_894 {c : ℂ} (u : W.aux_sym_9184 (o.pr (g • x)) a c) : W.aux_sym_9184 (o.pr x) (W.π (o.mat g) a) c := by
  obtain ⟨j, p, -, q, -, dp, dq, q0, w, r⟩ := (t.ev _ _ _).1 u
  exact aux_sym_5321 t (aux_lem_8148 dp) (aux_lem_8148 dq) (by rwa [aux_eq_lem_303, inv_inv]) (aux_eq_lem_4024 t w g) (by rwa [aux_eq_lem_303, aux_eq_lem_303, inv_inv])
theorem aux_eq_lem_254 (g : T.G) (a : W.F) : W.π (o.mat g⁻¹) (W.π (o.mat g) a) = a := by
  obtain ⟨j, p, q, -, -, q0, w⟩ := aux_sym_4111 (ψ a)
  have := aux_eq_lem_4024 t (aux_eq_lem_4024 t w g) g⁻¹
  rw [inv_inv, aux_eq_lem_28, aux_eq_lem_28, ← w] at this
  exact inj ψ (mul_right_cancel₀ (aux_ne_zero_lem_883 q0) this)
theorem aux_sym_4076 {T₀ : Finset (Fin (C.r 3))} (k : T₀ ∈ C.𝒯 3) (i : Fin (C.r 3)) {S X : Type} [CommRing S] [CommRing X] (ι : S →+* T.R)
    (n : Function.Injective ι) (y : m.κ → S) (r : ∀ k, ι (y k) = m.z k) (p : S →+* X)
    (u : ∀ l, l = i ∨ l ∈ T₀ → IsUnit (p (y (ε.symm l)))) : ∃ c ∈ m.χ, ∀ k ∈ c.support, IsUnit (p (y k)) := by
  classical
  obtain ⟨a, E, h1, h2, h3⟩ := t.is.1.aux_sym_7313
  have v : ∀ l, l = i ∨ l ∈ T₀ → IsUnit (p (y (E.symm fun _ => l))) := fun l q => by
    have : y (ε.symm l) * y (ε.symm l) ^ (a + 1) = y (E.symm fun _ => l) * ∏ j, y (ε.symm (E (ε.symm l) j)) := n (aux_eq_lem_11073 fun x => by
      obtain ⟨c, -, w⟩ := aux_sym_378 t x
      obtain ⟨b, w'⟩ := h1 x
      rw [aux_lem_7875] at w'
      simp only [map_mul, map_pow, map_prod, r]
      rw [w' (E.symm _)]
      nth_rw 1 [w']
      simp only [w, E.apply_symm_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring)
    have q := (u l q).mul ((u l q).pow (a + 1))
    rw [← map_pow, ← map_mul, this, map_mul] at q
    exact isUnit_of_mul_isUnit_left q
  refine ⟨(T₀.val.map (E.symm fun _ => ·) + .replicate (m.e - T₀.card) (E.symm fun _ => i)).toFinsupp, (h3 _).2 ⟨?_, T₀, k, fun l q =>
    ⟨E.symm fun _ => l, by simp [q, funext_iff], 0, by simp⟩⟩, fun l q => ?_⟩
  · exact (Multiset.toFinsupp_sum_eq _).trans (by simp [h2 _ k])
  · rw [Multiset.toFinsupp_support, Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_map, Multiset.mem_replicate] at q
    obtain ⟨l, q, rfl⟩ | ⟨-, rfl⟩ := q
    exacts [v l (.inr q), v i (.inl rfl)]
theorem aux_sym_3262 : W.aux_sym_6097 o m ε.symm := fun x τ c => by
  let S := (nonZeroDivisors ℂ).comap (T.ev x)
  have hS : S ≤ nonZeroDivisors T.R := fun _ k => mem_nonZeroDivisors_of_ne_zero (aux_ne_zero_lem_830 (nonZeroDivisors.ne_zero k))
  have u : ∀ r : S, IsUnit (τ.toRingHom r) := fun r =>
    MvPowerSeries.isUnit_iff_constantCoeff.2 ((c r).symm ▸ (nonZeroDivisors.ne_zero r.2).isUnit)
  have v := fun a : W.L (o.pr x) => (t.ev x _ _).1 (aux_lem_15961 (aux_mem_lem_2020 o x) a)
  let k := ((T.φ.comp ψ.toRingHom).comp (W.L (o.pr x)).subtype).codRestrict (Localization.subalgebra.ofField T.Ω S hS) fun a =>
    let ⟨_, p, _, q, _, _, _, q0, w, _⟩ := v a
    ⟨p, q, mem_nonZeroDivisors_of_ne_zero q0, (eq_mul_inv_iff_mul_eq₀ (aux_ne_zero_lem_883 (aux_ne_zero_lem_830 q0))).2 w⟩
  have key : ∀ (a : W.L (o.pr x)) p q, T.φ (ψ a) * T.ι q = T.ι p → IsLocalization.lift u (k a) * τ q = τ p := fun a p q w => by
    have := congrArg (IsLocalization.lift u) (Subtype.ext w : k a * algebraMap _ _ q = algebraMap _ _ p)
    rwa [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at this
  refine ⟨(IsLocalization.lift u).comp k, fun a => ?_, fun i n => ⟨(aux_iff_lem_1296 t).2 n, fun β l a r => key a _ _ ?_⟩⟩
  · obtain ⟨_, p, _, q, _, _, _, q0, w, r⟩ := v a
    have := congrArg MvPowerSeries.constantCoeff (key a p q w)
    rw [map_mul, c, c, ← r] at this
    exact mul_right_cancel₀ q0 this
  · rw [r, aux_sym_7014 t, div_mul_cancel₀ _ (aux_ne_zero_lem_883 (aux_ne_zero_lem_830 ((aux_iff_lem_1296 t).2 n)))]
theorem den (E : Finset W.F) : ∃ y ∈ D.X, ∀ a ∈ E, ∃ z, W.aux_sym_9184 y a z ∧ (z = 0 → a = 0) := by
  classical
  choose j p q dp dq q0 w using fun a => aux_sym_4111 (ψ a)
  have p0 : ∀ a, p a = 0 → a = 0 := fun a u => by simpa [u, q0] using w a
  obtain ⟨x, n⟩ := not_forall.1 (mt aux_lem_25856 (Finset.prod_ne_zero_iff.2 fun a (k : a ∈ E.erase 0) =>
    mul_ne_zero (mt (p0 a) (Finset.ne_of_mem_erase k)) (q0 a)))
  rw [map_prod] at n
  refine ⟨_, aux_mem_lem_2020 o x, fun a k => ?_⟩
  rcases eq_or_ne a 0 with rfl | u
  · exact ⟨0, aux_lem_19101 (aux_mem_lem_2020 o x), fun _ => rfl⟩
  have := Finset.prod_ne_zero_iff.1 n a (Finset.mem_erase.2 ⟨u, k⟩)
  rw [map_mul, mul_ne_zero_iff] at this
  exact ⟨_, aux_sym_5321 t (dp a) (dq a) this.2 (w a) (div_mul_cancel₀ _ this.2), fun r => (div_ne_zero this.1 this.2 r).elim⟩
theorem aux_sym_2804 (i) : W.B ⊤ 3 i ≤ W.Z ⊤ i := fun a u => by
  by_cases n : W.ζ 1 i = 0
  · have v : IsIntegral aux_sym_4014 a := isIntegral_trans (A := integralClosure aux_sym_4014 W.F) a (aux_lem_3233 (aux_sym_3820 (S := (integralClosure aux_sym_4014 W.F).toSubring)
      (aux_le_lem_7038 fun c _ => isIntegral_algebraMap) fun l => by simp [aux_sym_1752.f, n]) u.2)
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one aux_sym_4014 a (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible v))
    exact le_sup_left (a := aux_sym_2745 _ _) (aux_sym_3826 trivial)
  obtain ⟨e, h⟩ := aux_decl_401 t n
  obtain ⟨j, f, p, -, rfl⟩ := aux_eq_lem_3843 (V := ⊤) t h aux_lem_7786 t.is.1.aux_sym_5807 u
  exact aux_mem_lem_470 (V := ⊤) t h f (m.aux_lem_30255 (m.aux_sym_7997.1 p).1)
omit t
theorem aux_decl_362 : AuxNs76 := fun D C s K T o m ε W ψ _ _ _ t => by
  refine ⟨fun y k => ?_, den t, fun d α h y k a z => ?_, fun d α h i l => ?_, fun d α d' β h h' => ?_, fun a => ?_, fun y k i => ?_,
    fun M i η v c n ⟨T₀, k, u⟩ => ?_, fun M i η y y' v n p p' => ?_, fun γ h y k u => ?_, aux_sym_2804 t, aux_sym_3262 t⟩
  · obtain ⟨x, rfl⟩ := aux_lem_10893 o k
    refine ⟨fun c => aux_sym_5321 t (alg_hom_lem_50 c) aux_lem_22058 (by simp) (by rw [t.cs, map_one, mul_one]) (by simp), fun a n => ?_⟩
    obtain ⟨j, p, -, q, -, dp, dq, q0, w, r⟩ := (t.ev x _ _).1 (aux_lem_15961 k a)
    have p0 : T.ev x p ≠ 0 := r ▸ mul_ne_zero n q0
    exact (aux_sym_5321 t dq dp p0 (by rw [map_inv₀, map_inv₀, ← w, inv_mul_cancel_left₀ (left_ne_zero_of_mul (w ▸ aux_ne_zero_lem_883 (aux_ne_zero_lem_830 p0)))])
      (div_mul_cancel₀ _ p0)).aux_sym_208
  · obtain ⟨x, rfl⟩ := aux_lem_10893 o k
    obtain ⟨g, rfl⟩ := aux_eq_lem_6071 o h
    rw [← o.eqv]
    exact ⟨fun u => aux_eq_lem_254 t g a ▸ of_complex_lem_894 t ((inv_smul_smul g x).symm ▸ u), of_complex_lem_894 t⟩
  · obtain ⟨g, rfl⟩ := aux_eq_lem_6071 o h
    have q : ∀ {e}, aux_sym_1348 ψ (m.z (ε.symm i)) e → e (T.ρ g⁻¹ (m.z (ε.symm l))) = W.ζ (o.mat g) l / W.ζ 1 i := fun h =>
      inj ψ (by rw [h.2 1 _ (aux_lem_8148 (m.aux_sym_7014 _)), aux_sym_7014 t, pow_one])
    refine ⟨?_, fun y k => ?_⟩
    · by_cases n : W.ζ 1 i = 0
      · rw [n, div_zero]; exact zero_mem _
      obtain ⟨e, h⟩ := aux_decl_401 t n
      exact q h ▸ aux_lem_22489 (V := ⊤) t h (m.aux_lem_5776 _)
    obtain ⟨c, r⟩ := aux_sym_3240 t
    obtain ⟨u, v, w⟩ := (o.sc y k).2 g
    refine ⟨fun n => u.ne_zero (by rw [w, n, zero_pow T.kpos.ne']), fun n => ?_⟩
    have n' := ((r y k).2 i).trans_ne (mul_ne_zero (r y k).1 n)
    obtain ⟨e, h'⟩ := aux_decl_401 t ((aux_lem_10239 t).2 (aux_ne_zero_lem_830 n'))
    have a := aux_lem_9131 t h' n' (aux_lem_8148 (g := g⁻¹) (m.aux_sym_7014 (ε.symm l)))
    have b := aux_lem_9131 t h' n' (m.aux_sym_7014 (ε.symm l))
    have r' := (r _ (aux_mem_lem_1993 h k)).2 l
    rw [v, aux_sym_4702.aux_sym_6157.aux_sym_6412.aux_sym_4673, mul_comm, ← eq_div_iff u.ne_zero] at r'
    rw [q h', aux_eq_lem_303, inv_inv, r', div_div] at a
    rw [aux_eq_lem_6905 t h', (r y k).2 l] at b
    rw [(o.sc y k).1, (r y k).2 i, pow_one] at a b
    rw [mul_left_comm] at a
    rw [mul_div_mul_left _ _ (r y k).1] at a b
    exact ⟨by rwa [t.is.2.2, ← w], b⟩
  · obtain ⟨g, rfl⟩ := aux_eq_lem_6071 o h
    obtain ⟨g', rfl⟩ := aux_eq_lem_6071 o h'
    refine ⟨fun i l => inj ψ ?_, fun γ k => funext fun l => inj ψ (mul_right_cancel₀ (aux_ne_zero_lem_883 T.aux_sym_5277.1) ?_)⟩
    · rw [← map_mul, aux_sym_5578 t, t.pi, aux_sym_7014 t, map_div₀, aux_eq_lem_9955, aux_eq_lem_9955, mul_inv_rev, aux_eq_lem_12397]; rfl
    · obtain ⟨c, u, w⟩ := aux_lem_27154 t.is.1.aux_sym_5807 k
      rw [← w, ← map_mul, t.aux_sym_10622, t.aux_sym_10622, mul_inv_rev, aux_eq_lem_12397, m.aux_sym_961 _ _ (inv_mem u)]
  · obtain ⟨j, p, q, -, -, q0, w⟩ := aux_sym_4111 (ψ a)
    obtain ⟨A, v, r⟩ := m.aux_lem_22754 ![p, q]
    obtain ⟨M, n, u⟩ := (o.op A).1 v.op
    refine ⟨3 * M, ⟨by positivity, dvd_mul_right _ _⟩, aux_le_lem_1040 (dvd_mul_left _ _) (aux_iff_lem_75.2 fun γ k => ?_)⟩
    obtain ⟨g, c⟩ := aux_eq_lem_6071 o (aux_lem_11085 k)
    have := aux_eq_lem_4024 t w g
    rw [show T.ρ g⁻¹ p = p from r 0 _ (inv_mem (u g γ k c)), show T.ρ g⁻¹ q = q from r 1 _ (inv_mem (u g γ k c)), ← w, c] at this
    exact inj ψ (mul_right_cancel₀ (aux_ne_zero_lem_883 q0) this)
  · obtain ⟨x, rfl⟩ := aux_lem_10893 o k
    rw [← aux_iff_lem_1296 t]
    refine ⟨fun n => ⟨(aux_lem_10239 t).2 (aux_ne_zero_lem_830 n), fun a u => ?_⟩, fun n => aux_lem_20389 t n.1 fun l => n.2 (aux_le_lem_7668 (aux_mem_lem_1974 l))⟩
    obtain ⟨e, h⟩ := aux_decl_401 t ((aux_lem_10239 t).2 (aux_ne_zero_lem_830 n))
    obtain ⟨j, f, -, q, rfl⟩ := aux_eq_lem_14387 (V := ⊤) t h u
    exact (aux_lem_9131 t h n q).aux_sym_208
  · obtain ⟨e, h⟩ := aux_decl_401 t n
    obtain ⟨A, L⟩ := aux_exists_lem_479 o M
    have l := aux_lem_26991 t.is.1 v L
    let p : aux_sym_4831 A →+* ℂ := η.comp (e.restrict _ _ fun f r => aux_mem_lem_1191 (V := ⊤) t h v L f (aux_sym_4702.aux_sym_6157.aux_sym_6412.aux_sym_5613 r))
    let y : m.κ → aux_sym_4831 A := fun k => ⟨_, fun g r => m.aux_sym_961 k g (l.le r)⟩
    have p1 : p (y (ε.symm i)) = 1 := (congrArg η (Subtype.ext (h.aux_sym_62 (m.aux_sym_7014 _)))).trans η.map_one
    obtain ⟨x, r⟩ := m.aux_sym_9066 (aux_sym_4831 A).val ⟨p, fun b => c _ b (alg_hom_eq_lem_108 t h b)⟩ l.op (·.2) (fun b w => (congrArg p (Subtype.ext w)).trans p.map_zero)
      y (fun _ => rfl) ((aux_sym_4076 t k i (aux_sym_4831 A).val.toRingHom Subtype.val_injective y (fun _ => rfl) p fun l q => q.elim
        (fun q => q ▸ p1 ▸ isUnit_one) fun q => (u l q _ (aux_eq_lem_6905 t h l)).isUnit).imp fun _ => And.imp_right fun w k q => (w k q).ne_zero)
    refine ⟨o.pr x, fun ⟨a, w⟩ => ?_⟩
    obtain ⟨j, f, q, -, rfl⟩ := aux_eq_lem_3843 (V := ⊤) t h v L w
    exact (r ⟨f, (m.aux_sym_7997.1 q).1⟩ : η _ = T.ev x f).symm ▸ aux_lem_9956 t h ((r (y _)).symm.trans p1) f
  · obtain ⟨e, h⟩ := aux_decl_401 t n
    obtain ⟨A, L⟩ := aux_exists_lem_479 o M
    have l := aux_lem_26991 t.is.1 v L
    have b := aux_mem_lem_1191 (V := ⊤) t h v L
    have q : ∀ {y}, W.aux_sym_3628 y η → ∃ x, o.pr x = y ∧ ∀ f r, T.ev x f = η ⟨_, b f r⟩ := fun p => by
      obtain ⟨x, rfl⟩ := aux_lem_10893 o p.aux_sym_208
      obtain ⟨x', r, w⟩ := aux_sym_4764 o (aux_lem_20389 t n fun k => p.le (aux_eq_lem_6905 t h k ▸ b _ (m.aux_le_lem_1756 l.le (m.aux_mem_lem_1810 _ _))))
      exact ⟨x', r, fun f u => (r ▸ aux_lem_9956 t h w f).aux_lem_361 (p ⟨_, b f u⟩)⟩
    obtain ⟨x, rfl, r⟩ := q p
    obtain ⟨x', rfl, r'⟩ := q p'
    obtain ⟨g, u, rfl⟩ := m.sep A l.op l.le x x' fun f k => (r' f (aux_sym_4702.aux_sym_6157.aux_sym_6412.aux_sym_5613 k)).trans (r f (aux_sym_4702.aux_sym_6157.aux_sym_6412.aux_sym_5613 k)).symm
    obtain ⟨γ, w, c⟩ := (aux_iff_lem_1186 L).1 u
    exact ⟨γ, w, by rw [o.eqv, c, aux_eq_lem_2869]⟩
  · obtain ⟨x, rfl⟩ := aux_lem_10893 o k
    obtain ⟨g, r, w⟩ := aux_lem_27154 t.is.1.aux_sym_5807 h
    obtain ⟨c, q⟩ := (o.im.2 x (g • x)).1 (by rw [o.eqv, w, aux_eq_lem_2869, u])
    rw [m.free g r x c q, map_one, ← aux_sym_1308] at w
    exact Units.ext (aux_lem_3805 w).symm

end aux_sym_6671.aux_sym_2206.aux_sym_5471
