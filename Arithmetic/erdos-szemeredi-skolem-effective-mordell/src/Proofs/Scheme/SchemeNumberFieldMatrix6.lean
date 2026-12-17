import Proofs.NumberField.NumberFieldMatrixLinearMapEq3
import Proofs.Matrix.MatrixLinearMapComplexIff2
import Proofs.Scheme.SchemeNumberFieldRingHom
import Proofs.NumberField.NumberFieldMatrixFinrank

namespace AuxNs4304

open AuxNs2092.K AuxNs1944 AuxNs372 aux_sym_2950.T aux_sym_1701 aux_sym_9917 aux_sym_4240 aux_sym_4240.aux_sym_7528 Matrix Filter Topology

variable {g m : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {σ : RingAut ℂ}

theorem of_complex_lem_206 (s : aux_sym_4990 Ω) {a a'} {d : ℂ} (h : ∀ b, σ (aux_sym_317 m Ω a b) = d * aux_sym_317 m Ω a' b) :
    complexDef_472 (aux_sym_7047 m Ω) σ (aux_sym_5201 Ω a) (aux_sym_5201 Ω a') := by
  simp only [s.aux_eq_lem_3278, Pi.smul_apply, smul_eq_mul, map_mul] at h
  exact ⟨_, funext fun b => ((eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (aux_sym_6445.aux_ne_zero_lem_866 _))).2 (h b)).trans (by
    rw [← mul_assoc d, ← mul_assoc]
    rfl)⟩

theorem aux_lem_15742 {k : ℕ} (k₀ : k ≠ 0) {z w} (h : complexDef_472 (aux_sym_7047 (4 * k) Ω) σ z w) :
    complexDef_472 (aux_sym_7047 4 Ω) σ (k • z) (k • w) := by
  have lt (a : Fin 4) : k * a < 4 * k := by nlinarith [a.2, k₀.bot_lt]
  have sub (b : aux_sym_6119 (Fin g) 4) : ∃ b', ∀ z, aux_sym_7047 4 Ω (k • z) b = aux_sym_7047 (4 * k) Ω z b' := by
    refine ⟨(fun i => ⟨_, lt (b.1 i)⟩, fun i => ⟨_, lt (b.2 i)⟩), fun z => ?_⟩
    rw [aux_sym_7047, aux_sym_7047, show aux_sym_283 (m := 4 * k) _ = aux_sym_283 b by ext <;> simp only [aux_sym_283] <;> push_cast <;> field_simp,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, Nat.cast_mul, mul_assoc]
  refine h.imp fun c hc => funext fun b => ?_
  obtain ⟨b', e⟩ := sub b
  rw [Pi.smul_apply, e, e]
  exact congrFun hc b'

theorem aux_eq_lem_3068 {E : ℚ → aux_sym_4014} {θ : aux_sym_9092 (Fin g) → aux_sym_4014} (h : AuxNs5024 2 E θ) {U : aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin g)} (m₀ : m ≠ 0)
    (hU : ∀ a, (2 * m ^ 2) • a ∈ aux_sym_1701.AuxStruct291 _ → U a - a ∈ aux_sym_1701.AuxStruct291 _) {a b} (ha : m • a ∈ aux_sym_1701.AuxStruct291 _) (hb : m • b ∈ aux_sym_1701.AuxStruct291 _) :
    E (aux_sym_4960 (U a) (U b)) = E (aux_sym_4960 a b) := by
  have key {a} (ha : m • a ∈ aux_sym_1701.AuxStruct291 (Fin g)) : ∃ y ∈ aux_sym_1701.AuxStruct291 _, U a = a + (2 * m) • y := by
    obtain ⟨b, rfl⟩ := aux_eq_lem_9315 (m := 2 * m) (by positivity) a
    exact ⟨_, hU b (by rwa [smul_smul, show m * (2 * m) = 2 * m ^ 2 by ring] at ha),
      by rw [smul_sub, add_sub_cancel, map_nsmul]⟩
  obtain ⟨x, hx, p⟩ := key ha
  obtain ⟨y, hy, q⟩ := key hb
  obtain ⟨r, -, e₁, -⟩ := AuxNs4764.aux_eq_lem_15078 ha hy
  obtain ⟨s, -, e₂, -⟩ := AuxNs4764.aux_eq_lem_15078 hx hb
  obtain ⟨t, -, e₃, -⟩ := AuxNs4764.aux_eq_lem_15078 hx hy
  rw [p, q, ← mul_one (E (aux_sym_4960 a b)), ← aux_eq_lem_14985 h (r + s + 2 * m ^ 2 * t), ← h.add]
  congr 1
  simp only [MvpolyMatrixNs4.aux_eq_lem_9959, map_add, map_nsmul, LinearMap.smul_apply, LinearMap.add_apply] at e₁ e₂ e₃ ⊢
  simp only [nsmul_eq_mul] at e₁ e₂ ⊢
  push_cast
  linear_combination 2 * e₁ + 2 * e₂ + 4 * m ^ 2 * e₃

variable {K : AuxStruct297} {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {j : V (Fin g) →+ AuxStruct232 A e} {hσ : ∀ z ∈ K, σ (e z) = e z}

open CategoryTheory in
theorem aux_eq_zero_lem_499 (t : aux_sym_1065 A Ω j) {n : ℕ} {a'} (h : j (n • a') = 0) : ∃ a, j (n • a) = 0 ∧ aux_sym_4629 A hσ (j a) = j a' := by
  obtain ⟨a, ha⟩ := t.aux_sym_1139 (aux_sym_4629 A (σ := σ.symm) (fun z m => σ.symm_apply_eq.2 (hσ z m).symm) (j a'))
  refine ⟨a, by rw [map_nsmul, ha, ← map_nsmul, ← map_nsmul, h, map_zero], ?_⟩
  rw [ha]
  refine AuxNs372.aux_sym_3628.ext ?_
  change AuxNs372.schemeRingHomDef_27 (σ : ℂ →+* ℂ) ≫ AuxNs372.schemeRingHomDef_27 (σ.symm : ℂ →+* ℂ) ≫ (j a').aux_decl_92 = _
  rw [← Category.assoc, ← AlgebraicGeometry.Spec.map_comp, ← CommRingCat.ofHom_comp]
  simp

theorem aux_lem_31043 (t : aux_sym_1065 A Ω j) (h : ∀ (n : ℕ) a a', n ≠ 0 → j (n • a) = 0 → aux_sym_4629 A hσ (j a) = j a' →
    complexDef_472 (aux_sym_7047 4 Ω) σ (aux_sym_5201 Ω a) (aux_sym_5201 Ω a')) {a a'} (p : aux_sym_4629 A hσ (j a) = j a') :
    complexDef_472 (aux_sym_7047 4 Ω) σ (aux_sym_5201 Ω a) (aux_sym_5201 Ω a') := by
  have s := t.sg
  obtain ⟨Λ, -, aux_sym_4982⟩ := ring_hom_complex_iff_lem_7 s
  obtain ⟨P, hP⟩ := s.aux_lem_29120
  obtain ⟨q, hq⟩ := t.aux_decl_295 hσ (P a')
  have key : ∀ i l, q (P a') i * aux_sym_7047 4 Ω (P a') l = q (P a') l * aux_sym_7047 4 Ω (P a') i := fun i l => by
    have c1 := fun i l => ((continuousAt_pi.1 hq.self_of_nhds.1.continuousAt i).mul
      (continuousAt_pi.1 (aux_sym_4982.diff (P a')).continuousAt l)).comp P.continuous.continuousAt
    refine tendsto_nhds_unique_of_frequently_eq (c1 i l) (c1 l i)
      (((mem_closure_iff_frequently.1 (aux_lem_20540 a')).and_eventually
        (P.continuous.continuousAt.eventually hq)).mono fun b ⟨⟨n, v, n₀, r⟩, _, w⟩ => ?_)
    obtain ⟨k, k₀, hk⟩ := t.ker.2
    obtain ⟨b₀, z, y⟩ := aux_eq_zero_lem_499 (hσ := hσ) t (n := k * n) (a' := b) (by
      rw [mul_smul, ← Nat.cast_smul_eq_nsmul ℝ n, r, hk _ (aux_iff_lem_303.2 ⟨v, rfl⟩)])
    obtain ⟨d, hd⟩ := w _ _ y (by rw [hP])
    obtain ⟨c, hc⟩ := h _ _ _ (mul_ne_zero k₀ n₀) z y
    have d0 : d ≠ 0 := fun z => (of_complex_lem_663 (aux_lem_33308 s) σ).ne b₀ (by rw [hd, z, zero_smul])
    have e1 := fun i => congrFun hd i
    have e2 := fun i => congrFun hc i
    simp only [s.aux_eq_lem_3278, map_mul, e2, Pi.smul_apply, smul_eq_mul] at e1
    refine mul_left_cancel₀ d0 ?_
    simp only [Function.comp, Pi.mul_apply]
    rw [← mul_assoc, ← mul_assoc, ← e1, ← e1, hP]
    ring
  obtain ⟨d, hd⟩ := hq.self_of_nhds.2 a a' p (by rw [hP])
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (s.aux_ne_zero_lem_1108 (m := 4) (by decide) four_ne_zero a')
  refine of_complex_lem_206 s (d := d * q (P a') l / aux_sym_317 4 Ω a' l) fun i => ?_
  rw [congrFun hd i, div_mul_eq_mul_div, eq_div_iff hl, s.aux_eq_lem_3278, ← hP]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_assoc, mul_left_comm (q _ i), key, mul_left_comm _ (q _ l), ← mul_assoc]

theorem eq_of_number_field_lem_28 [NumberField K] (t : aux_sym_1065 A Ω j) (principal : ∀ l, j (aux_sym_5846 l) = 0) {M : ℕ} (M₀ : M ≠ 0) (h_step_21241 : 8 ∣ M)
    (root : σ (ex (1 / 8)) = ex (1 / 8)) (fixed : ∀ P, (4 * M ^ 2) • P = 0 → aux_sym_4629 A hσ P = P) :
    (∀ b : aux_sym_6119 (Fin g) M, σ (complexDef_561 b) = complexDef_561 b) ∧
      ∀ a a', aux_sym_4629 A hσ (j a) = j a' → complexDef_472 (aux_sym_7047 M Ω) σ (aux_sym_5201 Ω a) (aux_sym_5201 Ω a') := by
  have s := t.sg
  obtain ⟨P, hP⟩ := s.aux_lem_29120
  obtain ⟨ε, hε⟩ := aux_sym_4240.K.eq_of_ring_hom_complex_lem_32 e
  obtain ⟨_, _, X, π, aux_sym_8675, rfl, hπ⟩ := number_field_eq_of_matrix_complex_lem_2 t hε
  obtain ⟨γ, hγ⟩ := eq_of_ring_hom_complex_lem_51 e hσ
  have inj := AuxNs372.injective_of_ring_hom_lem_3 A (i := algebraMap K aux_sym_4014) e rfl
  have ker (a) : j a = 0 ↔ a ∈ aux_sym_5109 g := ⟨fun h => t.ker.1 h, fun h => (aux_iff_lem_303.1 h).elim fun l q => q ▸ principal l⟩
  have act (Q : AuxNs372.AuxStruct92 A) : aux_sym_4629 A hσ (AuxNs372.aux_sym_3628.map A e rfl Q) = AuxNs372.aux_sym_3628.map A e rfl (γ • Q) :=
    (aux_sym_4831.eq_of_ring_hom_lem_227 rfl _ _ (ring_hom_alg_hom_eq_lem_28 hσ) Q).trans (aux_sym_4831.eq_of_ring_hom_lem_227 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm
  have fix {n : ℕ} (d : n ∣ 4 * M ^ 2) (Q : AuxNs372.AuxStruct92 A) (h : n • Q = 0) : γ • Q = Q := inj ((act Q).symm.trans
    (fixed _ (d.elim fun c q => by rw [← map_nsmul, q, mul_nsmul, h, nsmul_zero, map_zero])))
  have zero (a) (h : a ∈ aux_sym_1701.AuxStruct291 _) : π (1 • a) = 0 := inj (by rw [one_smul, hπ, map_zero, ker, aux_iff_lem_2033]; exact h)
  obtain ⟨c, θ, aux_sym_5355, law⟩ := (aux_sym_8675.aux_decl_215 one_ne_zero zero).aux_decl_3
  replace law := law γ (aux_sym_8675.aux_sym_4565 one_ne_zero zero (e.injective (by rw [← hγ, hε]; simpa using root))
    (fix ((h_step_21241.trans (dvd_pow_self M two_ne_zero)).mul_left 4)))
  have aux_sym_2332 := X.aux_sym_7835.aux_sym_2332 2 le_rfl
  have up {m n : ℕ} {a : aux_sym_9092 (Fin g)} (d : m ∣ n) (h : m • a ∈ aux_sym_1701.AuxStruct291 _) : n • a ∈ aux_sym_1701.AuxStruct291 _ :=
    d.elim fun c q => by rw [q, mul_nsmul]; exact nsmul_mem h c
  have one {N : ℕ} {U : aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin g)} (u : ∀ a, (4 * M ^ 2 * N) • a ∈ aux_sym_1701.AuxStruct291 _ → Unit →
      γ • π a = π (U a)) (a) (h : (4 * M ^ 2) • a ∈ aux_sym_1701.AuxStruct291 _) : U a - a ∈ aux_sym_1701.AuxStruct291 _ := aux_sym_8675.ker.1 (by
    rw [AddMonoidHom.mem_ker, map_sub, ← u a (up (dvd_mul_right _ _) h) (),
      fix dvd_rfl _ (by rw [← map_nsmul, ← zero _ h, one_smul]), sub_self])
  have c₀ : c ≠ 0 := (aux_ne_zero_lem_413 aux_sym_5355 0).elim fun _ => left_ne_zero_of_mul
  have mem (a) : aux_sym_5201 X.Ω a ∈ auxDef_170 X.Ω ↔ j a = 0 := by
    rw [ker, aux_iff_lem_303]
    exact ⟨fun ⟨l, q⟩ => ⟨_, P.injective (by rw [hP, ← q]; exact (complex_eq_of_matrix_lem_102 _ l).symm)⟩,
      fun ⟨l, q⟩ => ⟨Sum.elim l.1 l.2, q ▸ (complex_eq_of_matrix_lem_102 _ _).symm⟩⟩
  have rat {n : ℕ} (n₀ : n ≠ 0) {a} (h : j (n • a) = 0) : ∃ b, aux_sym_152 b = a := AuxNs4764.aux_eq_lem_13947
    ((aux_iff_lem_303.1 ((ker _).1 h)).elim fun l q => ⟨n, l, n₀, (Nat.cast_smul_eq_nsmul ℝ n a).trans q⟩)
  have val (m a b) : aux_sym_317 m X.Ω (aux_sym_152 a) b = c * e (aux_sym_10744 m ε θ a b) := by
    rw [← aux_sym_4814.aux_eq_lem_11672, aux_sym_1701.aux_sym_10744, aux_sym_1701.aux_sym_10744, map_mul, aux_sym_5355.ex, aux_sym_5355.aux_sym_5344, mul_left_comm]
  have tor {m : ℕ} (h : Even m) (m₀ : m ≠ 0) : AuxNs104 e (auxDef_170 X.Ω) (aux_sym_7047 m X.Ω) :=
    have k := aux_lem_1779 s h m₀
    ⟨k.1, k.2, k.4, k.3, k.5, fun z n n₀ q => by
      obtain ⟨a, rfl⟩ := P.surjective z
      rw [← map_nsmul, hP, mem] at q
      obtain ⟨a, rfl⟩ := rat n₀ q
      exact ⟨_ * c, aux_sym_10744 m ε θ a, hP ▸ ((eq_inv_smul_iff₀ (aux_sym_6445.aux_ne_zero_lem_866 _)).2 (s.aux_eq_lem_3278 m (aux_sym_152 a)).symm).trans
        (funext fun b => by rw [Pi.smul_apply, val]; exact (mul_assoc _ _ _).symm)⟩⟩
  have fin {m : ℕ} (h : Even m) (d : m ∣ M) (n : ℕ) (a a') (n₀ : n ≠ 0) (q : j (n • a) = 0)
      (p : aux_sym_4629 A hσ (j a) = j a') : complexDef_472 (aux_sym_7047 m X.Ω) σ (aux_sym_5201 X.Ω a) (aux_sym_5201 X.Ω a') := by
    have m₀ := ne_zero_of_dvd_ne_zero M₀ d
    obtain ⟨a, rfl⟩ := rat n₀ q
    replace q := up (dvd_mul_left n (4 * M ^ 2)) (aux_iff_lem_1845.1 ((ker _).1 q))
    obtain ⟨U, ⟨-, u₁⟩, aux_sym_2424⟩ := law (4 * M ^ 2 * n) (by positivity)
    refine (iff_of_complex_lem_21 (tor h m₀) (of_complex_lem_206 s (a' := aux_sym_152 (U a)) (d := σ c / c) fun b => ?_)).2 (by
      rw [← hP, ← map_sub, hP, mem, map_sub, ← p, ← hπ, ← hπ, act]
      exact sub_eq_zero.2 (congrArg _ (aux_sym_2424 a q ()).symm))
    obtain ⟨y, y₁, y₂, y₃⟩ := eq_of_linear_map_lem_24 aux_sym_2332 m₀ (fun x k => one aux_sym_2424 x
      (up (mul_dvd_mul (by decide) (pow_dvd_pow_of_dvd d 2)) k)) (MvpolyMatrixNs52.aux_mem_lem_1292 m₀ b)
    have aux_sym_5581 := up ((d.trans (dvd_pow_self M two_ne_zero)).mul_left 4 |>.mul_right n) (MvpolyMatrixNs52.aux_mem_lem_1292 m₀ b)
    have aux_sym_4055 : (4 * M ^ 2 * n) • m • a ∈ aux_sym_1701.AuxStruct291 _ := by rw [smul_comm]; exact nsmul_mem q m
    have aux_sym_9551 := (aux_lem_20576 s one_ne_zero).aux_sym_5201 (m • U a + aux_sym_9366 b) y y₁
    beta_reduce at aux_sym_9551
    rw [aux_sym_5355.aux_sym_5344, aux_sym_5355.aux_sym_5344, mul_left_comm, mul_right_inj' c₀, ← hε, ← map_mul, e.injective.eq_iff] at aux_sym_9551
    rw [val, val, map_mul, hγ, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ c₀, aux_sym_10744, aux_sym_10744, map_mul γ.1,
      (u₁ _ aux_sym_5581).2 _ aux_sym_4055, (u₁ _ (by rw [smul_add]; exact add_mem aux_sym_4055 aux_sym_5581)).1, map_add, map_nsmul, y₂, ← add_assoc, aux_sym_9551,
      ← mul_assoc, ← aux_sym_2332.add, ← mul_one (ε (aux_sym_4960 (aux_sym_9366 b) _)), ← y₃, ← aux_sym_2332.add]
    congr 4
    simp only [aux_sym_4960, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_comm (m • U a).1,
      dotProduct_comm (m • U a).2]
    ring
  have ev : Even M := even_iff_two_dvd.2 (.trans (by decide) h_step_21241)
  refine ⟨fun b => ?_, fun a a' p => ?_⟩
  · have := NeZero.mk M₀
    obtain ⟨U, ⟨-, u₁⟩, aux_sym_2424⟩ := law (4 * M ^ 2 * 1) (by positivity)
    have d : M ∣ 4 * M ^ 2 * 1 := ⟨4 * M, by ring⟩
    rw [show complexDef_561 b = e (ε (aux_sym_4960 (aux_sym_9366 (b.1, 0)) (aux_sym_9366 (0, b.2)))) by
      simp [hε, complexDef_561, aux_sym_4960, aux_sym_9366, aux_sym_283, aux_sym_822, dotProduct], hγ, (u₁ _ (up d (MvpolyMatrixNs52.aux_mem_lem_1292 M₀ _))).2 _
      (up d (MvpolyMatrixNs52.aux_mem_lem_1292 M₀ _)), aux_eq_lem_3068 aux_sym_2332 M₀ (fun x k => one aux_sym_2424 x (up ⟨2, by ring⟩ k)) (MvpolyMatrixNs52.aux_mem_lem_1292 M₀ _)
      (MvpolyMatrixNs52.aux_mem_lem_1292 M₀ _)]
  obtain ⟨φ, hφ⟩ : ∃ φ, complexDef_558 (Λ := auxDef_170 X.Ω) (aux_sym_7047 M X.Ω) σ φ := by
    refine aux_sym_2264.exists_of_complex_lem_6 (tor ev M₀) hγ (fun z n n₀ q => ?_) fun w w' n n₀ q q' => ?_
    · obtain ⟨a, rfl⟩ := P.surjective z
      obtain ⟨a', ha⟩ := t.aux_sym_1139 (aux_sym_4629 A hσ (j a))
      rw [← map_nsmul, hP, mem] at q
      exact ⟨_, hP ▸ fin ev dvd_rfl n _ _ n₀ q ha.symm⟩
    obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨b', rfl⟩ := P.surjective w'
    rw [← map_nsmul, hP, mem] at q q'
    obtain ⟨a, ha, ha'⟩ := aux_eq_zero_lem_499 (hσ := hσ) t q
    obtain ⟨b, hb, hb'⟩ := aux_eq_zero_lem_499 (hσ := hσ) t q'
    refine ⟨P a, P b, ?_⟩
    rw [← map_add, ← map_add, hP]
    exact ⟨fin ev dvd_rfl n _ _ n₀ ha ha', fin ev dvd_rfl n _ _ n₀ hb hb', fin ev dvd_rfl n _ _ n₀
      (by rw [smul_add, map_add, ha, hb, add_zero]) (by rw [map_add, map_add, ha', hb', map_add])⟩
  have four := aux_lem_31043 t (fin (by decide) (.trans (by decide) h_step_21241)) p
  obtain ⟨k, rfl⟩ := (show 4 ∣ 8 by decide).trans h_step_21241
  have k₀ := right_ne_zero_of_mul M₀
  obtain ⟨z, hz⟩ : ∃ z, k • z = aux_sym_5201 X.Ω a :=
    ⟨(k : ℂ)⁻¹ • _, by rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 k₀)]⟩
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (φ z)
  rw [← hz] at four ⊢
  refine hφ _ _ ?_
  rw [QuotientAddGroup.mk_nsmul, map_nsmul, ← hw, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_iff_sub_mem]
  exact (iff_of_complex_lem_21 (tor (by decide) four_ne_zero) (aux_lem_15742 k₀ (hφ _ _ hw.symm))).1 four

end AuxNs4304
