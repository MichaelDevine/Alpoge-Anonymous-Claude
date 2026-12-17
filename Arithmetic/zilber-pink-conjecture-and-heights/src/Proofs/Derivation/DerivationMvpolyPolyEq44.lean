import Proofs.IntermediateField.IntermediateFieldPolyMatrixLe7

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.AuxNs64.P
open aux_sym_6671.aux_sym_4702 MvPowerSeries Matrix
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext

variable {T : aux_sym_6157} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {p : ℕ} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ}
theorem aux_eq_lem_3546 {σ R : Type} [CommRing R] (i : σ) (F : MvPowerSeries σ R) : aux_decl_266 i F = pderiv i F :=
  MvPowerSeries.ext fun μ => (mul_comm _ _).trans (coeff_pderiv F μ).symm
theorem aux_sym_1734 (G : AuxStruct77 m V p) (R : aux_sym_6687 r) : CharP κ p := (CharP.charP_iff_prime_eq_zero G.1).2 ((map_natCast r p).symm.trans
  ((R.1 _).2 (aux_sym_6412.mem_of_alg_hom_complex_lem_3 (c := p) (by simpa using aux_sym_10943 G) _ (by simp))))
theorem eq_of_prime_lem_41 (hp : p.Prime) {a : m.A V ⊤} (h : a.1 ∈ T.aux_sym_2745 V ⊤) : ∃ b : m.A V ⊤, b.1 ∈ T.aux_sym_2745 V ⊤ ∧ a = b ^ p := by
  obtain ⟨_, ⟨k, -⟩, e⟩ := h
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq ‹aux_sym_4014› hp.pos
  have : c.1 ∈ V := (V.valuation_le_one_iff _).1 ((pow_le_one_iff hp.ne_zero).1 ((map_pow _ _ _).symm.trans_le (aux_sym_4613 k)))
  exact ⟨⟨_, m.aux_sym_3826 this⟩, ⟨c, ⟨this, trivial⟩, rfl⟩, Subtype.ext (e.symm.trans (map_pow _ _ _))⟩
theorem aux_lem_21514 {B L : Type} [CommRing B] [CommRing L] (χ : B →+* L) (δ : B →+ L) (l : ∀ a b, δ (a * b) = χ a * δ b + χ b * δ a)
    (b : B) (n : ℕ) : δ (b ^ (n + 1)) = (n + 1 : ℕ) * χ b ^ n * δ b := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, l, ih, map_pow]; push_cast; ring

theorem eq_zero_of_ring_hom_lem_6 (G : AuxStruct77 m V p) (R : aux_sym_6687 r) {c} (hc : c ∈ m.χ) {I : aux_sym_6119 m} (h0 : r ⟨_, aux_mem_lem_1971 G c I⟩ ≠ 0) {L : Type} [Field L]
    (χ : κ →+* L) (δ : m.A V ⊤ →+ L) (l : ∀ a b, δ (a * b) = χ (r a) * δ b + χ (r b) * δ a) (z : ∀ b, δ (aux_sym_5491 m V (I b)) = 0)
    (a : m.A V ⊤) : δ a = 0 := by
  have := aux_sym_1734 G R
  obtain ⟨N, e⟩ := @And.right _ _ (aux_decl_227 T m V p G c hc I L) (Module.compHom L (χ.comp r)) δ l (by
    rintro a (h | ⟨b, h⟩)
    · obtain ⟨b, -, rfl⟩ := eq_of_prime_lem_41 G.1 h
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero G.1.ne_zero
      rw [aux_lem_21514 (χ.comp r) δ l, ← map_natCast χ, CharP.cast_eq_zero, map_zero, zero_mul, zero_mul]
    · exact (Subtype.ext h : aux_sym_5491 m V (I b) = a) ▸ z b) a ⟨_, aux_mem_lem_1971 G c I⟩ rfl
  exact (mul_eq_zero.1 e).resolve_left ((map_pow (χ.comp r) _ N).trans_ne (pow_ne_zero N ((map_ne_zero χ).2 h0)))

theorem aux_eq_lem_11666 (R : aux_sym_6687 r) (δ : m.A V ⊤ →+ κ) (l : ∀ a b, δ (a * b) = r a * δ b + r b * δ a) (z : ∀ a, a.1 ∈ T.aux_sym_2745 V ⊤ → δ a = 0) :
    ∃ D : Derivation ℤ κ κ, ∀ a, D (r a) = δ a := by
  have s : ∀ a b, r a = r b → δ a = δ b := fun a b e => sub_eq_zero.1 ((map_sub δ a b).symm.trans (by
    have h := (R.1 (a - b)).1 (by rw [map_sub, e, sub_self])
    generalize a - b = a at h
    induction h using Submodule.span_induction with
    | mem a h => exact h.elim fun c k => z a ⟨c, ⟨aux_sym_5023 k.1, trivial⟩, k.2.symm⟩
    | zero => exact map_zero δ
    | add a b _ _ x y => rw [map_add, x, y, add_zero]
    | smul a b h x => rw [smul_eq_mul, l, x, (R.1 b).2 h]; simp))
  choose a a' n q using aux_sym_4111 R
  have k : ∀ y b b', y * r b' = r b → r b' * ((δ (a y) - y * δ (a' y)) / r (a' y)) = δ b - y * δ b' := fun y b b' e => by
    have := s (b' * a y) (b * a' y) (by rw [map_mul, map_mul, ← q, ← e]; ring)
    rw [l, l, ← q, ← e] at this
    rw [← mul_div_assoc, div_eq_iff (n y)]
    linear_combination this
  have o : δ 1 = 0 := z 1 (one_mem _)
  have aux_sym_6544 : ∀ x y, r (a' x * a' y) ≠ 0 := fun x y => by simp [n]
  refine ⟨.mk' (AddMonoidHom.mk' (fun y => (δ (a y) - y * δ (a' y)) / r (a' y)) fun x y => mul_left_cancel₀ (aux_sym_6544 x y)
    ((k _ (a x * a' y + a' x * a y) _ (by simp only [map_add, map_mul, ← q]; ring)).trans ?_)).toIntLinearMap fun x y =>
      mul_left_cancel₀ (aux_sym_6544 x y) ((k _ (a x * a y) _ (by simp only [map_mul, ← q]; ring)).trans ?_), fun b => by
        simpa [o] using k _ b 1 (by simp)⟩
  all_goals
    have := n x
    have := n y
    simp only [map_add, map_mul, l, ← q, smul_eq_mul, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.mk'_apply]
    field_simp
    ring

theorem aux_lem_21458 (ja : auxDef_6107) (pb : derivationLinIndepPrimeDef) : auxDef_7453 := by
  classical
  rintro T m - V p κ - _ - r - G - R - can c hc I h e h0
  obtain rfl : ⟨_, aux_mem_lem_1971 G c I⟩ = h := Subtype.ext e.symm
  obtain ⟨Θ, θ⟩ := aux_sym_5344 T m V p G c hc I fun z => h0 ((congrArg r (Subtype.ext z)).trans (map_zero r))
  generalize hH : (⟨_, aux_mem_lem_1971 G c I⟩ : m.A V ⊤) = H at h0 e
  let ι := T.ι.comp (m.A V ⊤).subtype
  have ii : Function.Injective ι := aux_injective_lem_259.comp Subtype.val_injective
  choose N g hg using fun i (a : m.A V ⊤) => show ∃ (N : ℕ) (g : m.A V ⊤), ι (H ^ N) * derivationMvpolyRingHomDef Θ θ.c0 i (ι a) = ι g from
    (θ.reg a (.single i 1)).imp fun N ⟨g, x, y⟩ => ⟨⟨g, y a.2⟩, by rw [coeff_eq_of_ring_hom_lem_3, ← hH]; exact x⟩
  have n0 : ∀ n, r (H ^ n) ≠ 0 := fun n => by simp [h0]
  have k : ∀ i a h' g', ι h' * derivationMvpolyRingHomDef Θ θ.c0 i (ι a) = ι g' → r h' * (r (g i a) / r (H ^ N i a)) = r g' := fun i a h' g' e => by
    rw [← mul_div_assoc, div_eq_iff (n0 _), ← map_mul, ← map_mul]
    exact congrArg r (ii (by rw [map_mul, map_mul, ← hg, ← e]; ring))
  choose D hD using fun i => aux_eq_lem_11666 R (.mk' (fun a => r (g i a) / r (H ^ N i a)) fun a b => mul_left_cancel₀ (n0 (N i a + N i b))
    ((k i _ _ (H ^ N i b * g i a + H ^ N i a * g i b) (by simp only [map_add, map_mul, pow_add, ← hg]; ring)).trans (by
      simp only [map_add, map_mul, map_pow, pow_add]; field_simp))) (fun a b => mul_left_cancel₀ (n0 (N i a + N i b))
    ((k i _ _ (a * H ^ N i a * g i b + b * H ^ N i b * g i a) (by
      simp only [map_add, map_mul, pow_add, ← hg, Derivation.leibniz, smul_eq_mul]; ring)).trans (by
      simp only [map_add, map_mul, map_pow, pow_add, AddMonoidHom.mk'_apply]; field_simp))) fun a ⟨b, _, q⟩ => by
    simpa using k i a 1 0 (by simp [show ι a = aux_decl_458 T b from congrArg T.ι q.symm, coeff_eq_of_ring_hom_lem_3, θ.cs, coeff_C])
  replace k : ∀ i a h' g', ι h' * derivationMvpolyRingHomDef Θ θ.c0 i (ι a) = ι g' → r h' * D i (r a) = r g' := fun i a => hD i a ▸ k i a
  have aux_sym_3462 : (of fun i b => derivationMvpolyRingHomDef Θ θ.c0 i (T.ι (m.z (I b)))) = 1 := Matrix.ext fun i j => by
    simp [coeff_eq_of_ring_hom_lem_3, θ.co, coeff_C, coeff_X, one_apply, Finsupp.single_left_inj]
  have aux_sym_5111 : ∀ i b, ι 1 * derivationMvpolyRingHomDef Θ θ.c0 i (ι (aux_sym_5491 m V (I b))) = ι (if i = b then 1 else 0) := fun i b => by
    rw [map_one, one_mul, apply_ite ι, map_one, map_zero]; exact congrFun₂ aux_sym_3462 i b
  have du : ∀ i b, D i (r (aux_sym_5491 m V (I b))) = if i = b then 1 else 0 := fun i b => by
    simpa [apply_ite r] using k i (aux_sym_5491 m V (I b)) 1 _ (aux_sym_5111 i b)
  have aux_sym_3023 : ∀ (L : Type) [Field L] (χ : κ →+* L) (δ : m.A V ⊤ →+ L), (∀ a b, δ (a * b) = χ (r a) * δ b + χ (r b) * δ a) →
      ∀ a, δ a = ∑ i, δ (aux_sym_5491 m V (I i)) * χ (D i (r a)) := fun L _ χ δ l a => sub_eq_zero.1 (eq_zero_of_ring_hom_lem_6 G R hc (hH ▸ h0) χ
    (.mk' (fun a => δ a - ∑ i, δ (aux_sym_5491 m V (I i)) * χ (D i (r a))) fun a b => by
      simp only [map_add, mul_add, Finset.sum_add_distrib]; ring) (fun a b => by
      simp only [AddMonoidHom.mk'_apply, l, map_mul, map_add, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        mul_left_comm (δ _), ← Finset.mul_sum]; ring) (fun b => by simp [du, apply_ite χ]) a)
  have sp : ∀ (L : Type) [Field L] (χ : κ →+* L) (δ : κ →+ L), (∀ a b, δ (a * b) = χ a * δ b + χ b * δ a) →
      ∀ y, δ y = ∑ i, δ (r (aux_sym_5491 m V (I i))) * χ (D i y) := fun L _ χ δ l y => by
    obtain ⟨a, a', z, q⟩ := aux_sym_4111 R y
    have s : ∀ a, δ (r a) = ∑ i, δ (r (aux_sym_5491 m V (I i))) * χ (D i (r a)) :=
      aux_sym_3023 L χ (δ.comp r.toAddMonoidHom) fun a b => (congrArg δ (map_mul r a b)).trans (l _ _)
    have := s a
    rw [← q, l, s a'] at this
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib, mul_left_comm (δ _),
      ← Finset.mul_sum, add_right_inj] at this
    exact mul_left_cancel₀ ((map_ne_zero χ).2 z) this
  have := aux_sym_1734 G R
  have := Fact.mk G.1
  refine ⟨D, Matrix.ext du, sp, fun I' J J' a b => ?_, fun j y ⟨d, a, a', h1, h2, z, q⟩ => ?_, fun y => ⟨(pb κ p _ _ D (Matrix.ext du)).2
    (fun δ z => Derivation.ext fun y => (sp κ (.id κ) δ.toLinearMap.toAddMonoidHom δ.leibniz y).trans (by simp [z])) y, ?_⟩,
    fun i a h' e' => ?_⟩
  · obtain ⟨M, hM⟩ := (Set.finite_range fun q : _ × _ => N q.1 (aux_sym_5491 m V (I' q.2))).bddAbove
    let B := of fun i b => H ^ (M - N i (aux_sym_5491 m V (I' b))) * g i (aux_sym_5491 m V (I' b))
    have aux_sym_8407 : ∀ i b, ι (H ^ M) * derivationMvpolyRingHomDef Θ θ.c0 i (ι (aux_sym_5491 m V (I' b))) = ι (B i b) := fun i b => by
      rw [show B i b = _ * _ from rfl, map_mul, ← hg, ← mul_assoc, ← map_mul, pow_sub_mul_pow _ (hM ⟨(i, b), rfl⟩)]
    have j := ja T m m 1 1 .refl 1 1 .refl 1 1 can aux_lem_21190 aux_lem_21190 rfl rfl I I' _ aux_sym_3462
    rw [aux_decl_458, map_one, map_one, one_mul, one_mul, ← a, ← b] at j
    have := congrArg r (ii (a₁ := J' * ((H ^ M) ^ (T.n + 1)) ^ T.k) (a₂ := J * B.det ^ T.k) (by
      rw [map_mul, map_mul, map_pow, map_pow, map_pow ι B.det, ι.map_det, show ι.mapMatrix B = ι (H ^ M) • of fun i b =>
        derivationMvpolyRingHomDef Θ θ.c0 i (ι (aux_sym_5491 m V (I' b))) from Matrix.ext fun i b => (aux_sym_8407 i b).symm, det_smul, Fintype.card_fin, mul_pow,
        show ι J' = _ from j, mul_assoc, mul_comm (_ ^ T.k)]; rfl))
    rw [map_mul, map_mul, map_pow, map_pow, map_pow r B.det, r.map_det, show r.mapMatrix B = r (H ^ M) • of fun i b =>
      D i (r (aux_sym_5491 m V (I' b))) from Matrix.ext fun i b => (k _ _ _ _ (aux_sym_8407 i b)).symm, det_smul, Fintype.card_fin, mul_pow,
      mul_comm (_ ^ T.k), ← mul_assoc] at this
    exact mul_right_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (n0 M))) this
  · have s := aux_sym_3023 κ (.id κ) (.mk' (fun a => (aux_decl_234 r a).derivative.eval 1) fun a b => by simp) fun a b => by
      simp [eval_eq_lem_129]; ring
    have s1 := s a
    have s2 := s a'
    simp only [AddMonoidHom.mk'_apply, aux_eq_lem_3145 h1, aux_eq_lem_3145 h2, aux_eq_lem_3145 (a := aux_sym_5491 m V _) (m.aux_sym_7014 _), Polynomial.derivative_monomial,
      Polynomial.eval_monomial, one_pow, mul_one, Nat.cast_one, RingHom.id_apply, ← q, Derivation.leibniz, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, mul_left_comm (r (aux_sym_5491 m V _)), ← Finset.mul_sum, Nat.cast_add] at s1 s2
    exact mul_left_cancel₀ z (by linear_combination y * s2 - s1)
  · rintro ⟨y, rfl⟩ i
    simp
  obtain rfl : H = h' := Subtype.ext (e.trans e'.symm)
  refine ⟨_, _, map_pow r _ _ ▸ k _ _ _ _ (hg i a), fun x τ x0 t => ?_⟩
  obtain ⟨F, _, j, aux_sym_9285⟩ : ∃ (F : Type) (_ : Field F) (j : AuxNs30 T ℂ →+* F), Function.Injective j :=
    ⟨FractionRing (AuxNs30 T ℂ), inferInstance, algebraMap _ _, IsFractionRing.injective _ _⟩
  let ψ := j.comp ((τ : T.R →+* AuxNs30 T ℂ).comp (m.A V ⊤).subtype)
  have p0 : ∀ n, ψ (H ^ n) ≠ 0 := fun n => by
    rw [map_pow]
    exact pow_ne_zero n ((map_ne_zero_iff _ aux_sym_9285).2 fun z => x0 (by
      rw [← t.1, show τ H.1 = 0 from z, map_zero]))
  have k' : ∀ a h' g', ι h' * derivationMvpolyRingHomDef Θ θ.c0 i (ι a) = ι g' → ψ h' * (ψ (g i a) / ψ (H ^ N i a)) = ψ g' := fun a h' g' e => by
    rw [← mul_div_assoc, div_eq_iff (p0 _), ← map_mul, ← map_mul]
    exact congrArg ψ (ii (by rw [map_mul, map_mul, ← hg, ← e]; ring))
  obtain ⟨M, q⟩ := @And.right _ _ (aux_decl_227 T m V p G c hc I F) (Module.compHom F ψ) (.mk' (fun a => j (pderiv i (τ a.1)) -
    ψ (g i a) / ψ (H ^ N i a)) fun a b => mul_left_cancel₀ (p0 (N i a + N i b)) (by
      rw [mul_sub, k' _ _ (H ^ N i b * g i a + H ^ N i a * g i b) (by simp only [map_add, map_mul, pow_add, ← hg]; ring)]
      have := p0 (N i a)
      have := p0 (N i b)
      simp only [map_add, map_mul, pow_add, Subring.coe_add]
      field_simp
      ring)) (fun a b => mul_left_cancel₀ (p0 (N i a + N i b)) (by
      change _ * (_ - _) = _ * (ψ a * (_ - _) + ψ b * (_ - _))
      rw [mul_sub, k' _ _ (a * H ^ N i a * g i b + b * H ^ N i b * g i a) (by
        simp only [map_add, map_mul, pow_add, ← hg, Derivation.leibniz, smul_eq_mul]; ring)]
      have := p0 (N i a)
      have := p0 (N i b)
      simp only [map_add, map_mul, pow_add, Subring.coe_mul, Derivation.leibniz, smul_eq_mul,
        show ∀ a : m.A V ⊤, j (τ a.1) = ψ a from fun _ => rfl]
      field_simp
      ring)) (by
      rintro ⟨_, q⟩ (⟨b, -, rfl⟩ | ⟨b, rfl⟩) <;> refine sub_eq_zero.2 (.trans ?_ (one_mul _)) <;> rw [← map_one ψ]
      · rw [k' _ 1 0 (by simp [ι, coeff_eq_of_ring_hom_lem_3, θ.cs, coeff_C])]
        simp [alg_hom_complex_eq_lem]
      · refine .trans ?_ (k' _ 1 _ (aux_sym_5111 i b)).symm
        refine (congrArg (fun F => j (pderiv i F)) (t.2 b)).trans ?_
        obtain rfl | n := eq_or_ne i b
        · simp only [mvpoly_eq_lem_167, if_true, map_one]
        · simp only [mvpoly_eq_lem_167, if_neg n, if_neg n.symm, map_zero]) a H e
  have := sub_eq_zero.1 ((mul_eq_zero.1 q).resolve_left (p0 M))
  rw [eq_div_iff (p0 _), map_pow, mul_comm] at this
  exact aux_sym_9285 (by rw [map_mul, map_pow, aux_eq_lem_3546]; exact this)

end aux_sym_6671.AuxNs64.P
