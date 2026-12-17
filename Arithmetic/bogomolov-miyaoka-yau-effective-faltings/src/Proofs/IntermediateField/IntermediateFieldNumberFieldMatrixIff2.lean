import Proofs.NumberField.NumberFieldMatrixSubmoduleEqZero3

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs92
namespace AuxNs4304

open NumberField IntermediateField

section
variable {K : intermediateFieldDef_13} [NumberField K] {g k m n : ℕ} {c : AuxNs5881 g k m} {β : ℕ → ℕ}

omit [NumberField K] in
theorem norm_iff_lem_13 {A : SchemeStruct7 K} (x : 𝓞 K) :
    (∀ (w : auxDef_10727 K) (E : aux_decl_879 w), ‖E.e (x : K)‖ = 1 → auxDef_2373 A w) ↔
    (∀ (w : auxDef_10727 K) (E : aux_decl_879 w), ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 →
      auxDef_2373 A w) ∧
      ∀ (w : auxDef_10727 K) (E : aux_decl_879 w), ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1 →
        auxDef_2373 A w := by
  simp only [norm_iff_lem_2]
  refine ⟨fun h => ⟨fun w E o => h w E (mt (w.asIdeal.mul_mem_left 2) o),
    fun w E o => h w E (mt (w.asIdeal.mul_mem_left 3) o)⟩, fun h w E o => ?_⟩
  by_cases p : 2 * x ∈ w.asIdeal
  · exact h.2 w E fun q => o (by
      simpa only [show 3 * x - 2 * x = x by ring] using w.asIdeal.sub_mem q p)
  · exact h.1 w E p

end

end AuxNs4304

end

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix NumberField

variable {g k m n : ℕ} {K : intermediateFieldDef_13}

private theorem aux_injective_lem_385 :
    Function.Injective (auxDef_12637 : auxDef_246 (Fin g) m → _) :=
  fun _ _ e =>
  Prod.ext (funext fun i => Fin.ext (Int.natCast_inj.1 (congrFun (congrArg Prod.fst e) i)))
    (funext fun i => Fin.ext (Int.natCast_inj.1 (congrFun (congrArg Prod.snd e) i)))

private theorem aux_eq_lem_11869 {r s t : ℕ} (s₀ : s ≠ 0) (h : s * r = t)
    {a : auxDef_246 (Fin g) t}
    {x} (e : auxDef_12637 a = s • x) :
    ∃ b : auxDef_246 (Fin g) r, auxDef_12637 b = x := by
  subst h
  have one (u : Fin (s * r)) (z : ℤ) (e : ((u : ℕ) : ℤ) = s • z) :
    ∃ v : Fin r, ((v : ℕ) : ℤ) = z := by
    have p : (0 : ℤ) < s := Nat.cast_pos.2 s₀.bot_lt
    have q : ((u : ℕ) : ℤ) < s * r := by exact_mod_cast u.2
    rw [nsmul_eq_mul] at e
    lift z to ℕ using nonneg_of_mul_nonneg_right (e ▸ Nat.cast_nonneg _) p
    exact ⟨⟨z, Int.ofNat_lt.1 (lt_of_mul_lt_mul_left (e ▸ q) p.le)⟩, rfl⟩
  choose u hu using fun i => one _ _ (congrFun (congrArg Prod.fst e) i)
  choose v aux_sym_6589 using fun i => one _ _ (congrFun (congrArg Prod.snd e) i)
  exact ⟨(u, v), Prod.ext (funext hu) (funext aux_sym_6589)⟩

theorem AuxNs5881.AuxNs91.aux_lem_30523 [NumberField K] {c : AuxNs5881 g k m} (v : c.AuxNs91 K n) :
    ∃ (A : SchemeStruct7 K) (e : aux_sym_7787 →+* ℂ) (F : AuxNs4899 A e g) (Ω : _) (κ : ℂ),
      c.AuxNs566 A ∧
      AuxNs769 F.exp.ker Ω k ∧ κ ≠ 0 ∧ (∀ l, auxDef_12637 l = 0 → ∀ b,
        matrixComplexDef_110 Ω (auxDef_9866 b) = κ * e (c.table l b)) ∧
      ∀ r s : ℕ, r ≠ 0 → s * r = 16 * aux_sym_608 g k → ∀ γ : auxDef_1946 K,
        (∀ P : algHomDef_172 A, r • P = 0 → γ • P = P) ↔
        ∀ l, ∀ a ∈ c.classes, ∀ t, auxDef_12637 l = s • (auxDef_12637 a + k • t) →
          ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
  obtain ⟨e, Ω, κ, h_step_54887, aux_sym_6518, table⟩ := v.aux_sym_6334
  have k₀ := v.ne_zero
  have M₀ : aux_sym_608 g k ≠ 0 := by
    unfold aux_sym_608 auxDef_1742
    positivity
  have := NeZero.mk (show 16 * k * aux_sym_608 g k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : aux_decl_185 (aux_sym_608 g k)
    (auxDef_12637 (0 : auxDef_246 (Fin g) (16 * k * aux_sym_608 g k))) = 0 :=
    (congrArg _ aux_eq_zero_lem_1519).trans (smul_zero _)
  have hy (b) : AuxNs4304.aux_sym_1156 8 Ω b = κ * e (c.aux_sym_1156 b) := by
    obtain ⟨b', q⟩ := aux_eq_lem_14530 (s := 2 * k) (t := 16 * k) (by positivity) (by
      ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, aux_eq_lem_15779 h_step_54887, aux_decl_655, aux_eq_zero_lem_1142,
      zero_add, aux_eq_lem_14743 b', q,
      show aux_sym_1429 ((2 * k) • auxDef_12637 b) = (2 * k) • aux_sym_1429
        (auxDef_12637 b) from map_nsmul (auxDef_1591 g) _ _, AuxNs4304.aux_sym_1156,
        aux_eq_lem_14743]
    simp only [Complex.ofReal_zero, mul_zero, aux_eq_lem_15405, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  have h_step_36476 (b) : matrixComplexDef_110 Ω (auxDef_9866 b) = κ * e (c.table 0 b) := by
    rw [← table, t₀, aux_eq_lem_15779 h_step_54887, aux_decl_655, aux_eq_zero_lem_1142, zero_add]
    simp only [Complex.ofReal_zero, mul_zero, aux_eq_lem_15405, one_mul]
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := auxDef_6744 h_step_54887 k₀ (L := c.aux_decl_422) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by
    rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.complex_ne_zero_of_submodule_lem aux_sym_6518 M₀ (dvd_mul_right _ _) (fun b => by
    rw [show AuxNs4304.aux_sym_1156 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ aux_sym_6518]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table
      (v.aux_sym_2770.trans (by
      simp only [c.aux_iff_lem_881 k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.aux_exists_lem_33
  have cone := @h.aux_iff_lem_1772 _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := h_step_54887.complex_eq_lem_496
  have h_step_3980 (l) {a} (q : 16 • a = aux_decl_185 (aux_sym_608 g k) (auxDef_12637 l)) :
    AuxNs352 e (c.value · l) (f (P a)) :=
    (h.value a).imp fun _ r => ⟨r.1, hP ▸ r.2.trans (congrArg _ (funext fun i => q ▸ val i l))⟩
  have aux_sym_7083 : AuxNs352 e c.origin (f 0) := by
    simpa only [origin, map_zero] using h_step_3980 0 ((smul_zero _).trans t₀.symm)
  have fix (σ : ringHomSubgroupDef (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, aux_sym_3431, coord, aux_sym_7594⟩ := linear_map_complex_iff_of_number_field_lem K h.embeds
    (fun n z n₀ q => (tor.alg z n n₀ q).elim fun a ⟨y, r⟩ =>
      ⟨y, a, left_ne_zero_of_smul (r.symm.trans_ne (tor.ne z)), r⟩)
    fun σ => ⟨aux_sym_7083.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.aux_sym_1762.1 i), ← mul_assoc, r.1]⟩, fun z =>
        (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.aux_sym_1762.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  have mem (a) : P a ∈ Λ ↔ X.map a = 0 := hP ▸ h.mem_iff a
  have inj : Function.Injective (AuxNs3789.ringHomDef_94 A (i := algebraMap K aux_sym_7787) e rfl) :=
    injective_of_ring_hom_lem_10 (AuxNs4048.auxDef_3296 A) e rfl
  have rep (Q : algHomDef_172 A) : ∃ a, AuxNs3789.ringHomDef_94 A e rfl Q = F.exp (T (P a)) :=
    ((F.exp_fld_19.surj.comp (T.surjective.comp P.surjective)) _).imp fun _ => Eq.symm
  have aux_sym_2168 {r s : ℕ} (r₀ : r ≠ 0) (sr : s * r = 16 * aux_sym_608 g k) (l x)
    (hl : auxDef_12637 l = s • x) : ∃ R : algHomDef_172 A,
      AuxNs3789.ringHomDef_94 A e rfl R = F.exp (T (P ((r : ℝ)⁻¹ • auxDef_1591 g x))) ∧
        ∀ γ : auxDef_1946 K, γ • R = R ↔
        ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
    have M₁ : (aux_sym_608 g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
    have y := h_step_3980 l (a := (r : ℝ)⁻¹ • auxDef_1591 g x) (by
      rw [aux_decl_185, hl, show aux_sym_1429 (_ • x) = _ • auxDef_1591 g x from map_nsmul (auxDef_1591 g) _ _]
      match_scalars
      field_simp
      exact_mod_cast sr.symm.trans (mul_comm s r))
    exact (aux_sym_3431 _ _ y).imp fun R hR => ⟨hR, fun γ => aux_sym_7594 R _ γ ((coord R _ _ hR).2 y)⟩
  have cancel {r : ℕ} (r₀ : r ≠ 0) (x : auxDef_5114 (Fin g)) :
    r • (r : ℝ)⁻¹ • x = x ∧ (r : ℝ)⁻¹ • r • x = x := by
    simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0),
      inv_smul_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0), and_self]
  refine ⟨A, e, F, Ω, κ, ⟨ch, (coord 0 _ 0 (by simp)).2 aux_sym_7083, fun y => ?_⟩,
    ⟨h_step_54887, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_, fun z q => ?_⟩, aux_sym_6518,
    fun l hl => aux_injective_lem_385 (hl.trans rfl : auxDef_12637 l = auxDef_12637 0) ▸ h_step_36476,
    fun r s r₀ sr γ => ⟨fun four l a ha t hl => ?_, fun aux_sym_5096 Q hQ => ?_⟩⟩
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have aux_sym_4531 (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.aux_sym_4531, ∑ μ, Q μ * ∏ j,
      y (μ j) = 0 :=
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
    exact iff_of_matrix_complex_lem_2.2 ⟨l, by rw [hP]⟩
  · obtain ⟨l, rfl⟩ := iff_of_matrix_complex_lem_2.1 q
    rw [LinearMap.toMatrix'_mulVec, ← hP, ← map_nsmul, ← map_nsmul]
    exact (ker _).2 ((mem _).2 (X.exponent l))
  · obtain ⟨R, hR, iff⟩ := aux_sym_2168 r₀ sr l _ hl
    refine (iff γ).1 (four R (inj ?_))
    rw [map_nsmul, hR, ← map_nsmul, ← map_nsmul, ← map_nsmul, map_zero, (cancel r₀ _).1]
    exact (ker _).2 ((mem _).2 ((QuotientAddGroup.eq_zero_iff _).2
      ⟨_, AddSubgroup.subset_closure ⟨a, ha, t, rfl⟩, rfl⟩))
  · have := NeZero.mk (mul_ne_zero r₀ k₀)
    have all : ∀ l ∈ c.aux_decl_422, ∃ R : algHomDef_172 A,
        AuxNs3789.ringHomDef_94 A e rfl R = F.exp (T (P ((r : ℝ)⁻¹ • auxDef_1591 g l))) ∧ γ • R = R :=
          fun l hl => by
      induction hl using AddSubgroup.closure_induction with
      | mem _ q =>
        obtain ⟨a, ha, t, rfl⟩ := q
        obtain ⟨x, hr⟩ :=
          aux_eq_lem_2996 (m := r * k) (auxDef_12637 a + k • t)
        obtain ⟨u, hu⟩ := hr 0
        rw [show auxDef_12637 (0 : auxDef_246 (Fin g) (r * k)) = 0 from rfl, zero_add,
          zero_add] at hu
        obtain ⟨l, hl⟩ := aux_eq_lem_14530 (s := s) (t := 16 * k * aux_sym_608 g k)
          (left_ne_zero_of_mul (sr.trans_ne (by positivity))) (by rw [← mul_assoc, sr]; ring) x
        obtain ⟨R, hR, iff⟩ := aux_sym_2168 r₀ sr l _ hl
        refine ⟨R, ?_, (iff γ).2 (aux_sym_5096 l a ha (t - r • u) ?_)⟩
        · rw [hR, hu, map_add, map_zsmul, smul_add, map_add, map_add, map_add,
            natCast_zsmul, mul_smul, (cancel r₀ _).2,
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
    obtain ⟨l, hl, q⟩ := (QuotientAddGroup.eq_zero_iff _).1 ((mem (r • a)).1 ((ker _).1 (by
      rw [map_nsmul, map_nsmul, map_nsmul, ← ha, ← map_nsmul, hQ, map_zero])))
    obtain ⟨R, hR, hR'⟩ := all l hl
    rwa [show Q = R from inj (by rw [hR, ha, q, (cancel r₀ _).2])]

theorem AuxNs5881.AuxNs91.norm_iff_of_number_field_lem {K : intermediateFieldDef_13} [NumberField K] {g k m n : ℕ}
    {c : AuxNs5881 g k m} (v : c.AuxNs91 K n)
    (nine : 9 ∣ k) (aux_sym_1762 : ∀ B : SchemeStruct7 K, auxDef_10826 B = g → c.AuxNs566 B →
      auxDef_10164 B) {A : SchemeStruct7 K} (d : c.AuxNs566 A)
    (x : 𝓞 K) : c.AuxStruct145 K ((3 * x : 𝓞 K) : K) ↔
      ∀ (w : auxDef_10727 K) (E : aux_decl_879 w), ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1 →
        auxDef_2373 A w := by
  obtain ⟨B, e, F, Ω, κ, d', cover, aux_sym_6518, table, aux_sym_5096⟩ := v.aux_lem_30523
  have k₀ := v.ne_zero
  obtain ⟨k, rfl⟩ := nine
  have s₀ : 16 * k ≠ 0 := by omega
  have h_step_24692 : 16 * (9 * k) / 9 = 16 * k := by omega
  have e₃ : 16 * (9 * k) / 3 = 3 * (16 * k) := by omega
  have : NeZero (16 * (9 * k) * aux_sym_608 g (9 * k)) := ⟨by simp [aux_sym_608, auxDef_1742, k₀]⟩
  choose u hu using aux_eq_lem_14530 (g := g) (r := 9) (t := 16 * (9 * k)) s₀ (by ring)
  have rep : AuxNs352 e (fun b => c.table 0 (u b)) (AuxNs4304.aux_sym_1156 9 Ω) :=
    ⟨κ, aux_sym_6518, funext fun b => by
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    refine .trans (congrArg (matrixComplexDef_110 Ω) ?_) (table 0 rfl (u b))
    rw [aux_eq_lem_14743 (u b), hu,
      show aux_sym_1429 ((16 * k) • auxDef_12637 b) = (16 * k) • aux_sym_1429
      (auxDef_12637 b) from map_nsmul (auxDef_1591 g) _ _, aux_eq_lem_14743]
    push_cast
    match_scalars
    field_simp⟩
  have iso (w) : auxDef_2373 A w ↔ auxDef_2373 B w := by
    obtain ⟨a, a₀, ha⟩ := d
    obtain ⟨b, b₀, hb⟩ := d'
    exact ⟨(aux_lem_10412 b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).aux_lem_30702,
      (aux_lem_10412 a b (fun y => (ha y).trans (hb y).symm) a₀ b₀).aux_lem_30702⟩
  have good {w : auxDef_10727 K} (E : aux_decl_879 w) (h : ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1) :=
    (iso w).trans
    (F.iff_of_exp_lem_2 k₀ cover rep (aux_sym_1762 B F.dim_eq d') fun o =>
      (norm_iff_lem_2 E _).1 h (w.asIdeal.mul_mem_right x (by simpa [auxDef_4115] using o)))
  have three := aux_sym_5096 3 (16 * aux_sym_608 g (9 * k) / 3) three_ne_zero
    (Nat.div_mul_cancel ⟨16 * (16 * (3 * k) * auxDef_1742 g (16 * (9 * k))), by
      rw [aux_sym_608]; ring⟩)
  have lift {a : auxDef_246 (Fin g) (16 * (9 * k))} {t} (h : auxDef_12637 a = (16 * k) • t) :
    ∃ b, u b = a ∧ auxDef_12637 b = t :=
    (aux_eq_lem_11869 (r := 9) s₀ (by ring) h).imp fun b q => ⟨aux_injective_lem_385 (by
      rw [hu, q, h]), q⟩
  refine ⟨fun h w E o => (good E o).2 fun E' => ?_, fun h => ?_⟩
  · replace o := (norm_iff_lem_2 E' _).2 ((norm_iff_lem_2 E _).1 o)
    refine ⟨fun a b => ?_, fun s f => (three s).2 fun l a ha t q i j =>
      h.fixed l a ha t q i j E'.p E'.e s o f⟩
    obtain ⟨_, ⟨b', ⟨t, q⟩, rfl⟩, z⟩ :=
      h.aux_sym_5199 0 rfl (u a) (u b) ⟨_, h_step_24692 ▸ hu a⟩ ⟨_, h_step_24692 ▸ hu b⟩ E'.p E'.e o
    obtain ⟨b', rfl, q'⟩ :=
      lift (t := auxDef_12637 b + 3 • t) (by
        rw [q, hu, e₃, smul_add, mul_comm 3, mul_smul (16 * k)])
    exact ⟨b', t, q', z⟩
  have key (p : ℕ) [Fact p.Prime] (ι : aux_sym_7787 →+* PadicAlgCl p) (o : ‖ι ((3 * x : 𝓞 K) : K)‖ = 1) :=
    let E : aux_decl_879 (aux_sym_9762.idealAlgHomNormDef_2 (ι.comp (algebraMap K aux_sym_7787))) :=
      ⟨p, ι, fun _ => Iff.rfl⟩
    (good E o).1 (h _ E o) E
  refine ⟨?_, fun l a ha t q i j p _ ι s o f => (three s).1 ((key p ι o).2 s f) l a ha t q i j⟩
  rintro l hl a b ⟨s, hs⟩ ⟨t, ht⟩ p _ ι o
  obtain rfl : l = 0 := aux_injective_lem_385 hl
  obtain ⟨a, rfl, -⟩ := lift (h_step_24692 ▸ hs)
  obtain ⟨b, rfl, -⟩ := lift (h_step_24692 ▸ ht)
  obtain ⟨b', t', q, z⟩ := (key p ι o).1 a b
  exact ⟨_, ⟨u b', ⟨t', by rw [hu, hu, q, e₃, smul_add, mul_comm 3, mul_smul (16 * k)]⟩, rfl⟩, z⟩

end AuxNs4304

end
