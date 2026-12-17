import Proofs.MvPolynomial.MvpolyMatrixSubmodule32
import Proofs.NumberField.NumberFieldLinearMapRingHomIff

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 Matrix SchemeGaloisNs

variable {g k m n : ℕ} {K : AuxStruct297}

theorem iff_of_matrix_complex_lem_5 {Ω : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ} :
    z ∈ auxDef_170 Ω ↔ ∃ l, aux_sym_5201 Ω (aux_sym_5846 l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i => (v i : ℂ)) =
      aux_sym_5201 Ω (aux_sym_5846 (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [aux_sym_5201, aux_sym_5846, aux_sym_822, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, aux_sym_6589⟩ => ⟨_, (e v).symm.trans aux_sym_6589⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

theorem aux_eq_lem_7988 {r s t : ℕ} (s₀ : s ≠ 0) (h : s * r = t) (b : aux_sym_6119 (Fin g) r) :
    ∃ b' : aux_sym_6119 (Fin g) t, up b' = s • up b := by
  let f (x : Fin r) : Fin t := ⟨s * x, h ▸ Nat.mul_lt_mul_of_pos_left x.2 s₀.bot_lt⟩
  exact ⟨(f ∘ b.1, f ∘ b.2), by ext <;> simp [up, f]⟩

namespace AuxNs5881
variable (c : AuxNs5881 g k m)

def aux_decl_422 : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ)) := .closure {x | ∃ a ∈ c.classes, ∃ t, x = up a + k • t}

theorem aux_iff_lem_881 (k₀ : k ≠ 0) (b : aux_sym_6119 (Fin g) (16 * k)) :
    c.auxDef_11207 b ↔ AuxNs1177 (c.aux_decl_422.map (auxDef_1591 g)) ((16 : ℝ) • aux_sym_283 b) := by
  have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have e (l) : (∃ z : ℤ, sym ((16 : ℝ) • aux_sym_283 b) (auxDef_1591 g l) = z) ↔ (k : ℤ) ∣ (up b).1 ⬝ᵥ l.2 - (up b).2 ⬝ᵥ l.1 := by
    rw [aux_sym_10726, smul_smul, aux_eq_lem_6377, show auxDef_1591 g l = aux_sym_5846 l from rfl, aux_eq_lem_5543,
      show (16 : ℝ) * ((16 * k : ℕ) : ℝ)⁻¹ = (k : ℝ)⁻¹ by push_cast; field_simp]
    exact exists_congr fun z => by rw [inv_mul_eq_iff_eq_mul₀ k₁]; norm_cast
  refine ⟨?_, fun h a ha => (e _).1 (h _ ⟨_, AddSubgroup.subset_closure ⟨a, ha, 0, by simp⟩, rfl⟩)⟩
  rintro h _ ⟨l, hl, rfl⟩
  rw [e]
  induction hl using AddSubgroup.closure_induction with
  | mem _ q =>
    obtain ⟨a, ha, t, rfl⟩ := q
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, dotProduct_add, dotProduct_smul]
    rw [add_sub_add_comm, ← smul_sub, nsmul_eq_mul]
    exact (h a ha).add (dvd_mul_right _ _)
  | zero => simp
  | add _ _ _ _ p q => simpa only [Prod.fst_add, Prod.snd_add, dotProduct_add, add_sub_add_comm] using p.add q
  | neg _ _ p => simpa only [Prod.fst_neg, Prod.snd_neg, dotProduct_neg, neg_sub_neg, dvd_sub_comm] using p

end AuxNs5881

theorem aux_lem_27894 (good : numberFieldRingHomComplexDef_6) : auxDef_12125 := by
  intro g k m c K _ n hn v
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
  have hy (b) : aux_sym_1156 8 Ω b = κ * e (c.aux_sym_1156 b) := by
    obtain ⟨b', q⟩ := aux_eq_lem_7988 (s := 2 * k) (t := 16 * k) (by positivity) (by ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, aux_eq_lem_13289 h_step_54887, aux_sym_79, aux_eq_zero_lem_719, zero_add, aux_sym_10726 b', q,
      show aux_sym_5846 ((2 * k) • up b) = (2 * k) • aux_sym_5846 (up b) from map_nsmul (auxDef_1591 g) _ _, aux_sym_1156, aux_sym_10726]
    simp only [Complex.ofReal_zero, mul_zero, aux_eq_lem_5043, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := auxDef_6744 h_step_54887 k₀ (L := c.aux_decl_422) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.complex_ne_zero_of_submodule_lem aux_sym_6518 M₀ (dvd_mul_right _ _) (fun b => by
    rw [show aux_sym_1156 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ aux_sym_6518]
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
  refine ⟨A, (good K A e g F Ω k n c.aux_sym_1156 hn k₀ ⟨h_step_54887, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_,
    fun z q => ?_⟩ ⟨κ, aux_sym_6518, funext hy⟩).2 ⟨v.aux_sym_5199, fun w E γ Q hp hγ hQ => ?_⟩, ch,
    (coord 0 _ 0 (by simp)).2 aux_sym_7083, fun y => ?_⟩
  · rw [LinearMap.det_toMatrix']
    exact T.isUnit_det'.ne_zero
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [LinearMap.toMatrix'_mulVec] at q
    obtain ⟨l, rfl⟩ := X.integral a ((mem a).1 ((ker _).1 q))
    exact iff_of_matrix_complex_lem_5.2 ⟨l, by rw [hP]⟩
  · obtain ⟨l, rfl⟩ := iff_of_matrix_complex_lem_5.1 q
    rw [LinearMap.toMatrix'_mulVec, ← hP, ← map_nsmul, ← map_nsmul]
    exact (ker _).2 ((mem _).2 (X.exponent l))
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
        have M₁ : (aux_sym_608 g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
        have y := h_step_3980 l (a := (4 : ℝ)⁻¹ • auxDef_1591 g (up r)) (by
          rw [aux_decl_185, hl, show aux_sym_5846 (_ • up r) = _ • auxDef_1591 g (up r) from map_nsmul (auxDef_1591 g) _ _]
          match_scalars
          field_simp
          norm_num)
        obtain ⟨R, hR⟩ := aux_sym_3431 _ _ y
        refine ⟨R, ?_, (aux_sym_7594 R _ γ ((coord R _ _ hR).2 y)).2 fun i j => v.aux_sym_6812 l a ha (t - 4 • u) ?_ i j
          E.p E.e γ.1 hp hγ⟩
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

end AuxNs4304
