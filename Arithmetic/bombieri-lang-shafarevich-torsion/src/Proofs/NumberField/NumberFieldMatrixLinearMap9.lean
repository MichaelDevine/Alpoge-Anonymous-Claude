import Proofs.NumberField.NumberFieldMatrixRingHom2
import Proofs.Matrix.MatrixLinearMapAlgHomIff
import Proofs.Scheme.SchemeLocalRingRingHomEq

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 Matrix SchemeGaloisNs

variable {g k m n : ℕ} {K : AuxStruct297}

def AuxNs5881.AuxNs5938 (c : AuxNs5881 g k m) (γ : RingAut aux_sym_4014) : Prop :=
  ∀ l, ∀ a ∈ c.classes, ∀ t, up l = (4 * aux_sym_608 g k) • (up a + k • t) →
    ∀ i j, γ (c.value i l / c.value j l) = c.value i l / c.value j l

theorem AuxNs5881.AuxNs91.aux_lem_18434 [NumberField K] {c : AuxNs5881 g k m} (v : c.AuxNs91 K n) :
    ∃ A : AuxNs4256 K, dim A = g ∧ c.AuxNs566 A ∧ ∀ w, ¬ aux_sym_4569 w 2 → (AuxNs6688 A w ↔
      ∀ E : AuxNs79 w, primeDef_155 E.e c.aux_sym_1156 ∧ ∀ s : AuxNs181 K, ringHomPrimeNormDef_7 E.e 1 s.1 → c.AuxNs5938 s.1) := by
  obtain ⟨e, Ω, κ, h_step_54887, aux_sym_6518, table⟩ := v.aux_sym_6334
  have k₀ := v.ne_zero
  have M₀ : aux_sym_608 g k ≠ 0 := by
    unfold aux_sym_608 auxDef_1742
    positivity
  have := NeZero.mk (show 16 * k * aux_sym_608 g k ≠ 0 by positivity)
  have := NeZero.mk (show 4 * k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : aux_decl_185 (aux_sym_608 g k) (up (0 : aux_sym_6119 (Fin g) (16 * k * aux_sym_608 g k))) = 0 :=
    (congrArg _ aux_eq_zero_lem_1117).trans (smul_zero _)
  have hy (b) : AuxNs4304.aux_sym_1156 8 Ω b = κ * e (c.aux_sym_1156 b) := by
    obtain ⟨b', q⟩ := aux_eq_lem_7988 (s := 2 * k) (t := 16 * k) (by positivity) (by ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, aux_eq_lem_13289 h_step_54887, aux_sym_79, aux_eq_zero_lem_719, zero_add, aux_sym_10726 b', q,
      show aux_sym_5846 ((2 * k) • up b) = (2 * k) • aux_sym_5846 (up b) from map_nsmul (auxDef_1591 g) _ _, AuxNs4304.aux_sym_1156, aux_sym_10726]
    simp only [Complex.ofReal_zero, mul_zero, aux_eq_lem_5043, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := auxDef_6744 h_step_54887 k₀ (L := c.aux_decl_422) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.complex_ne_zero_of_submodule_lem aux_sym_6518 M₀ (dvd_mul_right _ _) (fun b => by
    rw [show AuxNs4304.aux_sym_1156 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ aux_sym_6518]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table (v.aux_sym_2770.trans (by
      simp only [c.aux_iff_lem_881 k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.aux_exists_lem_33
  have cone := @h.aux_iff_lem_1772 _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := h_step_54887.aux_lem_29120
  have h_step_3980 (l) {a} (q : 16 • a = aux_decl_185 (aux_sym_608 g k) (up l)) : AuxNs352 e (c.value · l) (f (P a)) :=
    (h.value a).imp fun _ r => ⟨r.1, hP ▸ r.2.trans (congrArg _ (funext fun i => q ▸ val i l))⟩
  have aux_sym_7083 : AuxNs352 e c.origin (f 0) := by
    simpa only [origin, map_zero] using h_step_3980 0 ((smul_zero _).trans t₀.symm)
  have fix (σ : SchemeGaloisNs.aux_sym_34 (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, aux_sym_3431, coord, aux_sym_7594⟩ := linear_map_complex_iff_of_number_field_lem K h.embeds
    (fun n z n₀ q => (tor.alg z n n₀ q).elim fun a ⟨y, r⟩ =>
      ⟨y, a, left_ne_zero_of_smul (r.symm.trans_ne (tor.ne z)), r⟩)
    fun σ => ⟨aux_sym_7083.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.aux_sym_1762.1 i), ← mul_assoc, r.1]⟩, fun z => (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.aux_sym_1762.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  have mem (a) : P a ∈ Λ ↔ X.map a = 0 := hP ▸ h.mem_iff a
  have inj : Function.Injective (aux_sym_3628.map A (i := algebraMap K aux_sym_4014) e rfl) := AuxNs372.injective_of_ring_hom_lem_3 (aux_sym_4240.aux_sym_7528.aux_sym_3836 A) e rfl
  have rep (Q : AuxStruct92 A) : ∃ a, aux_sym_3628.map A e rfl Q = F.exp (T (P a)) :=
    ((F.exp_fld_19.surj.comp (T.surjective.comp P.surjective)) _).imp fun _ => Eq.symm
  have aux_sym_2168 (l x) (hl : up l = (4 * aux_sym_608 g k) • x) : ∃ R : AuxStruct92 A,
      aux_sym_3628.map A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • auxDef_1591 g x))) ∧ ∀ γ : AuxNs181 K, γ • R = R ↔
        ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
    have M₁ : (aux_sym_608 g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    have y := h_step_3980 l (a := (4 : ℝ)⁻¹ • auxDef_1591 g x) (by
      rw [aux_decl_185, hl, show aux_sym_5846 (_ • x) = _ • auxDef_1591 g x from map_nsmul (auxDef_1591 g) _ _]
      match_scalars
      field_simp
      norm_num)
    exact (aux_sym_3431 _ _ y).imp fun R hR => ⟨hR, fun γ => aux_sym_7594 R _ γ ((coord R _ _ hR).2 y)⟩
  refine ⟨A, F.dim_eq, ⟨ch, (coord 0 _ 0 (by simp)).2 aux_sym_7083, fun y => ?_⟩, fun w odd =>
    (F.aux_iff_lem_128 k₀ ⟨h_step_54887, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_, fun z q => ?_⟩ ⟨κ, aux_sym_6518, funext hy⟩
      odd).trans (forall_congr' fun E => and_congr_right' (forall₂_congr fun γ _ =>
        ⟨fun four l a ha t hl => ?_, fun aux_sym_5096 Q hQ => ?_⟩))⟩
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have aux_sym_4531 (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.aux_sym_4531, ∑ μ, Q μ * ∏ j, y (μ j) = 0 :=
      (cone (ne.2 y₀)).trans (forall₂_congr fun Q _ => by
        simp only [Function.comp_apply, ← map_prod, ← map_mul, ← map_sum, map_eq_zero])
    refine ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, q⟩ => ?_⟩
    · obtain ⟨a, ha⟩ := rep Q
      obtain ⟨b, b₀, r⟩ := (coord Q y _ ha).1 hQ
      have y₀ := ne.1 (right_ne_zero_of_smul (r.symm.trans_ne (tor.ne _)))
      exact ⟨y₀, (aux_sym_4531 y₀).1 ⟨_, _, (eq_inv_smul_iff₀ b₀).2 r.symm⟩⟩
    · obtain ⟨z, b, r⟩ := (aux_sym_4531 y₀).2 q
      have b₀ := left_ne_zero_of_smul (r.symm.trans_ne (ne.2 y₀))
      have y : AuxNs352 e y (f z) := ⟨_, inv_ne_zero b₀, (eq_inv_smul_iff₀ b₀).2 r.symm⟩
      exact (aux_sym_3431 _ _ y).imp fun R hR => (coord R _ _ hR).2 y
  · rw [LinearMap.det_toMatrix']
    exact T.isUnit_det'.ne_zero
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [LinearMap.toMatrix'_mulVec] at q
    obtain ⟨l, rfl⟩ := X.integral a ((mem a).1 ((ker _).1 q))
    exact iff_of_matrix_complex_lem_5.2 ⟨l, by rw [hP]⟩
  · obtain ⟨l, rfl⟩ := iff_of_matrix_complex_lem_5.1 q
    rw [LinearMap.toMatrix'_mulVec, ← hP, ← map_nsmul, ← map_nsmul]
    exact (ker _).2 ((mem _).2 (X.exponent l))
  · obtain ⟨R, hR, iff⟩ := aux_sym_2168 l _ hl
    refine (iff γ).1 (four R (inj ?_))
    rw [map_nsmul, hR, ← map_nsmul, ← map_nsmul, ← map_nsmul, map_zero,
      show ∀ x : V (Fin g), 4 • (4 : ℝ)⁻¹ • x = x from fun x => by module]
    exact (ker _).2 ((mem _).2 ((QuotientAddGroup.eq_zero_iff _).2
      ⟨_, AddSubgroup.subset_closure ⟨a, ha, t, rfl⟩, rfl⟩))
  · have all : ∀ l ∈ c.aux_decl_422, ∃ R : AuxStruct92 A,
        aux_sym_3628.map A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • auxDef_1591 g l))) ∧ γ • R = R := fun l hl => by
      induction hl using AddSubgroup.closure_induction with
      | mem _ q =>
        obtain ⟨a, ha, t, rfl⟩ := q
        obtain ⟨r, hr⟩ := aux_sym_27 (m := 4 * k) (up a + k • t)
        obtain ⟨u, hu⟩ := hr 0
        rw [show up (0 : aux_sym_6119 (Fin g) (4 * k)) = 0 from rfl, zero_add, zero_add] at hu
        obtain ⟨l, hl⟩ := aux_eq_lem_7988 (s := 4 * aux_sym_608 g k) (t := 16 * k * aux_sym_608 g k) (by positivity)
          (by ring) r
        obtain ⟨R, hR, iff⟩ := aux_sym_2168 l _ hl
        refine ⟨R, ?_, (iff γ).2 (aux_sym_5096 l a ha (t - 4 • u) ?_)⟩
        · rw [hR, hu, map_add, map_zsmul, smul_add, map_add, map_add, map_add,
            show (4 : ℝ)⁻¹ • ((4 * k : ℕ) : ℤ) • auxDef_1591 g u = k • auxDef_1591 g u by module,
            (ker _).2 ((mem (k • auxDef_1591 g u)).2 (X.exponent u)), add_zero]
        · rw [hl, smul_sub, ← add_sub_assoc, hu]
          module
      | zero => exact ⟨0, by simp, smul_zero _⟩
      | add _ _ _ _ p q =>
        obtain ⟨R, p, p'⟩ := p
        obtain ⟨S, q, q'⟩ := q
        exact ⟨R + S, by simp only [map_add, smul_add, p, q], by rw [smul_add, p', q']⟩
      | neg _ _ p =>
        obtain ⟨R, p, p'⟩ := p
        exact ⟨-R, by simp only [map_neg, smul_neg, p], by rw [smul_neg, p']⟩
    obtain ⟨a, ha⟩ := rep Q
    obtain ⟨l, hl, q⟩ := (QuotientAddGroup.eq_zero_iff _).1 ((mem (4 • a)).1 ((ker _).1 (by
      rw [map_nsmul, map_nsmul, map_nsmul, ← ha, ← map_nsmul, hQ, map_zero])))
    obtain ⟨R, hR, hR'⟩ := all l hl
    rwa [show Q = R from inj (by rw [hR, ha, q, show (4 : ℝ)⁻¹ • 4 • a = a by module])]

open CategoryTheory in
theorem AuxNs6453.aux_lem_30702 {A B : AuxNs4256 K} (i : AuxNs6453 A B) {w : AuxNs5604 K} (h : AuxNs6688 B w) : AuxNs6688 A w := by
  obtain ⟨f, φ, hφ⟩ := i
  intro γ u n P o z
  have e := congrArg aux_sym_3628.hom (h γ u n (φ P) o (by rw [← map_nsmul, z, map_zero]))
  change schemeRingHomDef_32 _ (ring_hom_alg_hom_eq_lem_40 γ) ≫ (φ P).hom = _ at e
  rw [hφ, ← Category.assoc] at e
  exact (cancel_mono f.hom).1 e

theorem AuxNs5881.AuxNs91.aux_iff_lem_128 [NumberField K] {c : AuxNs5881 g k m} (v : c.AuxNs91 K n) {A : AuxNs4256 K}
    (d : c.AuxNs566 A) (w : AuxNs5604 K) (h : ¬ aux_sym_4569 w 2) : AuxNs6688 A w ↔
      ∀ E : AuxNs79 w, primeDef_155 E.e c.aux_sym_1156 ∧ ∀ s : AuxNs181 K, ringHomPrimeNormDef_7 E.e 1 s.1 → c.AuxNs5938 s.1 := by
  obtain ⟨B, -, ⟨b, b₀, hb⟩, good⟩ := v.aux_lem_18434
  obtain ⟨a, a₀, ha⟩ := d
  exact Iff.trans ⟨(aux_lem_10412 b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).aux_lem_30702,
    (aux_lem_10412 a b (fun y => (ha y).trans (hb y).symm) a₀ b₀).aux_lem_30702⟩ (good w h)

end AuxNs4304
