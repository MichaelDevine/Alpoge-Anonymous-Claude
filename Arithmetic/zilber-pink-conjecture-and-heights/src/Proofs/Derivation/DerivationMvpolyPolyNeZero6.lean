import Proofs.Derivation.DerivationMvpolyMatrix94

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Z.aux_sym_3900
open Matrix MvPolynomial Function Filter Topology
open aux_sym_9078.F (aux_sym_4014 mvpolyIdealComplexDef_8)
variable {K : Type} [Field K] [CharZero K] {s : ℕ} {δ : Fin s → Derivation ℚ K K} {L L₀ : Set K} {w : Fin s → K} {n : ℕ}

lemma aux_decl_321 {q : K} (h : AlgebraicIndependent ℚ w) (d : ¬ AlgebraicIndependent ℚ fun o : Option (Fin s) => o.elim q w) :
    ∃ Q : MvPolynomial (Option (Fin s)) ℚ, aeval (fun o : Option _ => o.elim q w) Q = 0 ∧
      aeval (fun o : Option _ => o.elim q w) (pderiv none Q) ≠ 0 := by
  have e : ∀ i : (Finset.univ.erase none : Finset (Option (Fin s))), ∃ a, i.1 = some a := fun i =>
    Option.ne_none_iff_exists'.1 (Finset.ne_of_mem_erase i.2)
  choose g hg using e
  obtain ⟨G, -, b⟩ := aux_sym_2832.K.mvpoly_aeval_ne_zero_of_finset_lem_2 (k := ℚ) (x := fun o : Option (Fin s) => o.elim q w) (I := Finset.univ.erase none) (j := none)
    (by convert h.comp g fun a b c => Subtype.ext (by rw [hg, hg, c]) using 2 with i; rw [hg]; rfl) (by simp)
    fun c => d (c.comp (fun o => ⟨o, by simp⟩) fun a b c => congrArg Subtype.val c)
  exact ⟨G, b⟩
lemma mvpoly_poly_eq_zero_lem_27 {σ : Type} {a : σ → K} {z : K} (h : IsIntegral (Algebra.adjoin ℚ (Set.range a)) z) :
    ∃ Q : Polynomial (MvPolynomial σ ℚ), Q.Monic ∧ Q.eval₂ (aeval a : _ →ₐ[ℚ] K) z = 0 := by
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨P, m, e⟩ := h
  obtain ⟨Q, rfl, -, m'⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := ((aeval a).rangeRestrict : _ →ₐ[ℚ] _).toRingHom)
    (Polynomial.map_surjective _ (aeval a).rangeRestrict_surjective P) m
  rw [Polynomial.eval₂_map] at e
  exact ⟨Q, m', e⟩
variable (δ L₀ n) in
structure AuxNs149 (R : Set K) (x x₁ : Fin s → K) : Prop where
  sg : ∀ q ∈ aux_sym_899 δ L₀ n, q ∉ R → q⁻¹ ∈ R
  m : ∀ a, x a ∈ aux_sym_899 δ L₀ n ∧ x₁ a ∈ L₀ ∧ x₁ a ∈ R
  aux_sym_4537 : ∀ x' : Fin s → K, (∀ a, x' a ∈ aux_sym_899 δ L₀ n ∧ x' a ∈ R) → aux_sym_2727 δ x' / aux_sym_2727 δ x ∈ R
lemma aux_sym_9066 (j : K →+* ℂ) {y : L → ℂ} (h : y ∈ aux_sym_3093 fun a : L => j a) : aux_sym_3628 y := fun P e =>
  aeval_eq_zero_of_mvpoly_lem_35 h P ((aux_sym_2832.aux_sym_7288.aux_sym_5461 j.toRatAlgHom _ P).trans (by rw [e, map_zero]))
lemma eq_of_ring_hom_complex_lem_50 (j : K →+* ℂ) {a : K} (m : a ∈ aux_sym_7723 L) : ev (fun a : L => j a) a = j a :=
  (aux_sym_2832.aux_sym_7288.aux_sym_5461 j.toRatAlgHom _ _).trans (congrArg j (aeval_eq_lem_39 m))
lemma aux_lem_7174 (y : L → ℂ) (a : K) : eval y (MvPolynomial.map (algebraMap ℚ ℂ) (aux_sym_5331 L a)) = ev y a := eval_map _ _ _

variable [Fintype L] {κ ι : Type} [Fintype κ] [Fintype ι] (j : K →+* ℂ) (π : κ → L) {I : Fin s → κ} {J : ι → κ}
lemma aux_decl_946 (sec : auxDef_4329) (S : AuxStruct23 δ L₀ fun a => π (I a)) {m i e k : ℕ} (hL : aux_sym_899 δ L₀ (k * i + 1) ⊆ L) (p0 : ∀ c, (π c).1 ∈ L₀)
    (bas : AuxNs2654 (fun a : L => j a) (π ∘ I)) {h : MvPolynomial κ ℂ} {Ξ : (aux_sym_8737 s → κ → ℂ) → aux_sym_8737 s → ℂ} {C : ℝ} {η : κ → ℂ}
    (hη : η = (fun a : L => j a) ∘ π) (h0 : eval η h ≠ 0)
    (H : ∀ β w, aux_sym_4509 η I β w → eval (β w) h ≠ 0 → (∀ β', β =ᶠ[𝓝 w] β' → Ξ β' w = Ξ β w) ∧ AnalyticAt ℂ (Ξ β) w ∧
      ∀ A (x : ℝ), AnalyticAt ℂ A w → 1 ≤ x → (∀ j, ‖β w j‖ ≤ 1 → AuxNs251 A i (fun w => β w j) w x) →
        ∀ c, ‖(of (A w)).det ^ m * Ξ β w * β w (J c)‖ ≤ C * x ^ e)
    (H0 : ∀ β, aux_sym_4509 η I β (η ∘ I) → β (η ∘ I) = η → Ξ β (η ∘ I) ≠ 0) :
    ∃ (g : MvPolynomial L ℂ) (f : (L → ℂ) → ℂ), eval (fun a : L => j a) g ≠ 0 ∧
      (∀ b ∉ mvpolyIdealComplexDef_8 aux_sym_4014 fun a : L => j a, ∃ y ∈ aux_sym_3093 fun a : L => j a, eval y b ≠ 0 ∧ f y ≠ 0) ∧
      ∀ y ∈ aux_sym_3093 fun a : L => j a, eval y g ≠ 0 → (∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ y' in 𝓝 y, y' ∈ aux_sym_3093 (fun a : L => j a) → f y' = F y') ∧
        ∃ x, Top δ L₀ (aux_sym_4028 y) (k * i) x ∧ ∀ c (x₁ : Fin s → K) (B : ℝ), 1 ≤ B → (∀ a, x₁ a ∈ L₀ ∧ aux_sym_4028 y (x₁ a) ≤ B) →
          ‖f y‖ * aux_sym_4028 y (π (J c)) ^ k * aux_sym_4028 y (aux_sym_2727 δ x₁) ^ (3 ^ i * e) ≤
            |C| ^ k * B ^ (2 * s * (3 ^ i * e)) * aux_sym_4028 y (aux_sym_2727 δ x) ^ (m * k + 3 ^ i * e) := by
  subst hη
  obtain ⟨g, aux_sym_6713, hg⟩ := sec s L _ _ bas
  choose! β aux_sym_8407 aux_sym_6691 aux_sym_5404 using hg
  have aux_sym_3389 : ∀ y ∈ aux_sym_3093 fun a : L => j a, eval y g ≠ 0 → β y (y ∘ π ∘ I) = y := fun y a b => ((aux_sym_6691 y a b).self_of_nhds a).symm
  have sp : ∀ q : L, ∃ Q : MvPolynomial (Option (Fin s)) ℚ, aeval (fun o : Option _ => o.elim q.1 fun a => (π (I a)).1) Q = 0 ∧
      aeval (fun o : Option _ => o.elim q.1 fun a => (π (I a)).1) (pderiv none Q) ≠ 0 := fun q =>
    aux_decl_321 (bas.1.of_comp j.toRatAlgHom) fun c => (AlgebraicIndependent.option_iff.1 (by
      convert c.map' (f := j.toRatAlgHom) j.injective using 2 with o; cases o <;> rfl)).2 (bas.2 q)
  choose Q aux_sym_1323 aux_sym_1492 using sp
  have aux_sym_4257 := fun q : L => aeval_mem_of_mvpoly_lem_48 (L := L) (u := fun o : Option _ => o.elim q.1 fun a => (π (I a)).1)
    (Option.rec (aux_lem_22892 q.2) fun a => aux_lem_22892 (π (I a)).2) (pderiv none (Q q))
  have aux_sym_2016 : ∀ y : L → ℂ, AnalyticAt ℂ (fun y : L → ℂ => y ∘ π ∘ I) y := fun y =>
    analyticAt_pi_iff.2 fun a => analyticAt_pi_iff.1 analyticAt_id _
  have ce : ∀ (P : MvPolynomial L ℂ) y, eval y P ≠ 0 → ∀ᶠ y' in 𝓝 y, eval y' P ≠ 0 := fun P y =>
    (continuous_eval P).continuousAt.eventually_ne
  have loc : ∀ y ∈ aux_sym_3093 fun a : L => j a, eval y g ≠ 0 → eval y (rename π h) ≠ 0 → ∀ᶠ y' in 𝓝 y, y' ∈ aux_sym_3093 (fun a : L => j a) →
      Ξ (fun z => β y' z ∘ π) (y' ∘ π ∘ I) = Ξ (fun z => β y z ∘ π) (y' ∘ π ∘ I) := fun y a b c => by
    filter_upwards [ce _ y b, ce _ y c, aux_sym_6691 y a b, (aux_sym_2016 y).continuousAt.eventually (aux_sym_8407 y a b).ev] with y' b' c' d1 d2 a'
    rw [eval_rename] at c'
    exact (H _ _ (d2.comp π) (by rwa [← d1 a'])).1 _ ((d2.aux_lem_361 (by rw [← d1 a']; exact aux_sym_6691 y' a' b')).fun_comp (· ∘ π))
  refine ⟨g * rename π h * ∏ q, MvPolynomial.map (algebraMap ℚ ℂ) (aux_sym_5331 L (aeval (fun o : Option _ => o.elim q.1 fun a => (π (I a)).1)
    (pderiv none (Q q)))), fun y => Ξ (fun z => β y z ∘ π) (y ∘ π ∘ I) ^ k, ?_, fun b hb => ?_, fun y hy g1 => ?_⟩
  · simp only [map_mul, map_prod, aux_lem_7174, eval_rename, eq_of_ring_hom_complex_lem_50 j (aux_sym_4257 _)]
    exact mul_ne_zero (mul_ne_zero aux_sym_6713 h0) (Finset.prod_ne_zero_iff.2 fun q _ => (map_ne_zero j).2 (aux_sym_1492 q))
  · have s1 := aux_sym_8407 _ aux_lem_25322 aux_sym_6713
    have e0 := aux_sym_3389 _ aux_lem_25322 aux_sym_6713
    have t := s1.1.continuousAt.tendsto
    rw [e0] at t
    obtain ⟨z, aux_sym_7014, aux_sym_619, aux_sym_2634, aux_sym_6603⟩ := ((not_eventually.1 fun c => hb (aux_sym_5404 _ aux_lem_25322 aux_sym_6713 b c)).and_eventually (s1.2.and
      ((t.eventually (loc _ aux_lem_25322 aux_sym_6713 (by rwa [eval_rename]))).and ((H _ _ (s1.comp π) (by rwa [e0])).2.1.continuousAt.eventually_ne
        (H0 _ (s1.comp π) (congrArg (· ∘ π) e0)))))).exists
    refine ⟨_, aux_sym_619.1, aux_sym_7014, pow_ne_zero _ ?_⟩
    rwa [aux_sym_2634 aux_sym_619.1, aux_sym_619.2]
  simp only [map_mul, map_prod, aux_lem_7174, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at g1
  obtain ⟨⟨g1, g2⟩, aux_sym_8244⟩ := g1
  have s1 := aux_sym_8407 y hy g1
  have e0 := aux_sym_3389 y hy g1
  obtain ⟨-, aux_sym_5420, aux_sym_2926⟩ := H _ _ (s1.comp π) (by rwa [e0, ← eval_rename])
  refine ⟨⟨fun y' => Ξ (fun z => β y z ∘ π) (y' ∘ π ∘ I) ^ k, (aux_sym_5420.comp_of_eq (aux_sym_2016 y) rfl).pow k,
    (loc y hy g1 g2).mono fun y' a b => congrArg (· ^ k) (a b)⟩, ?_⟩
  have G : AuxStruct77 δ L₀ (β y) (y ∘ π ∘ I) (k * i) := by
    have aux_sym_10718 : ∀ a, ev y a ≠ 0 → ∀ᶠ z in 𝓝 (y ∘ π ∘ I), ev (β y z) a ≠ 0 := fun a n =>
      (aux_sym_4205 s1.1 a).continuousAt.eventually_ne (show ev (β y (y ∘ π ∘ I)) a ≠ 0 by rw [e0]; exact n)
    filter_upwards [s1.ev, eventually_all.2 fun q => aux_sym_10718 _ (aux_sym_8244 q (Finset.mem_univ q))] with z a b
    exact ⟨a.1, aux_sym_9066 j a.2.self_of_nhds.1, fun q hq => S.aux_sym_1508 hL a.1 (a.2.mono fun z c => ⟨aux_sym_9066 j c.1, fun a =>
      ((aux_sym_9066 j c.1).val (π (I a))).trans (congrFun c.2 a)⟩) hq (aux_sym_1323 ⟨q, hL (.inl hq)⟩) (b ⟨q, hL (.inl hq)⟩)⟩
  have V := (aux_sym_9066 j hy).aux_sym_2124 (NormedField.toAbsoluteValue ℂ)
  obtain ⟨x, t⟩ := S.top V fun a c => aux_lem_22892 (hL c)
  obtain ⟨x₀, t₀⟩ := S.top V (n := 0) fun a c => aux_lem_22892 (hL (mono (by omega) c))
  refine ⟨x, t, fun c x₁ B aux_sym_10729 hB => ?_⟩
  have b := S.bound hL G (T := ‖Ξ (fun z => β y z ∘ π) (y ∘ π ∘ I)‖ * aux_sym_4028 y (π (J c))) (m := m) (i := i) (e := e)
    (mul_nonneg (norm_nonneg _) (V.nn _)) (abs_nonneg C) (fun A x a x1 aux_sym_6384 => by
      have := aux_sym_2926 A x a x1 (fun c c1 => (aux_sym_6384 _ (p0 c) ((congrArg norm (G.self_of_nhds.2.1.val (π c))).trans_le c1)).congr
        (G.mono fun z d => d.2.1.val _)) c
      rw [norm_mul, norm_mul, norm_pow, mul_assoc, e0, Function.comp_apply, ← (aux_sym_9066 j hy).val] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) (x₀ := x₀) (x' := x) (by rw [e0]; exact t₀)
    (by rw [e0]; exact t) k le_rfl x (by rw [e0]; exact t)
  rw [e0] at b
  have d := pow_le_pow_left₀ (V.nn _) ((t₀.2 x₁ fun a => (hB a).1).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (g := fun _ => B ^ 2) (fun a _ => by positivity) fun a _ => pow_le_pow_left₀ (by positivity) (max_le aux_sym_10729 (hB a).2) 2) (V.nn _))) (3 ^ i * e)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc] at d
  rw [norm_pow, ← mul_pow]
  refine (mul_le_mul_of_nonneg_left d (pow_nonneg (mul_nonneg (norm_nonneg _) (V.nn _)) k)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right b (by positivity)).trans_eq (by ring)

lemma aux_sym_7285 (p1 : aux_sym_9078.F.aux_sym_918) (aux_sym_5026 : mvpolyIdealComplexDef_39) (ib : mvpolyPolyIdealDef_3) (aux_sym_4711 : auxDef_2625) (S : AuxStruct23 δ L₀ w) (hL : aux_sym_899 δ L₀ (n + 1) ⊆ L) (u : ι → L) {c₀ : ι}
    (u0 : (u c₀).1 = 1) {g : MvPolynomial L ℂ} {f : (L → ℂ) → ℂ} {C : ℝ} {k e e' a : ℕ} (C0 : 0 ≤ C) (aux_sym_6713 : eval (fun a : L => j a) g ≠ 0)
    (nz : ∀ b ∉ mvpolyIdealComplexDef_8 aux_sym_4014 fun a : L => j a, ∃ y ∈ aux_sym_3093 fun a : L => j a, eval y b ≠ 0 ∧ f y ≠ 0)
    (H : ∀ y ∈ aux_sym_3093 fun a : L => j a, eval y g ≠ 0 → (∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ y' in 𝓝 y, y' ∈ aux_sym_3093 (fun a : L => j a) → f y' = F y') ∧
      ∃ x, Top δ L₀ (aux_sym_4028 y) n x ∧ ∀ c (x₁ : Fin s → K) (B : ℝ), 1 ≤ B → (∀ a, x₁ a ∈ L₀ ∧ aux_sym_4028 y (x₁ a) ≤ B) →
        ‖f y‖ * aux_sym_4028 y (u c) ^ k * aux_sym_4028 y (aux_sym_2727 δ x₁) ^ e ≤ C * B ^ e' * aux_sym_4028 y (aux_sym_2727 δ x) ^ a) :
    ∃ (z : K) (r : ℕ), z ≠ 0 ∧ 0 < r ∧ ∀ (R : Set L) (x x₁ : Fin s → L) c, AuxNs149 δ L₀ n (Subtype.val '' R) (x ·) (x₁ ·) →
      ∃ Q : Polynomial (MvPolynomial R ℚ), Q.Monic ∧ Q.eval₂ (aeval fun r : R => r.1.1 : _ →ₐ[ℚ] K)
        (z * (u c ^ k * aux_sym_2727 δ (x₁ ·) ^ e * (aux_sym_2727 δ (x ·))⁻¹ ^ a) ^ r) = 0 := by
  classical
  have pr := (p1 L aux_sym_4014 fun a => j a).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  have r1 : ∀ q ∈ aux_sym_899 δ L₀ (n + 1), q ∈ aux_sym_7723 L := fun q c => aux_lem_22892 (hL c)
  have le : ∀ y ∈ aux_sym_3093 fun a : L => j a, ∀ q ∈ L, aux_sym_4028 y q ≤ 1 + ‖y‖ := fun y hy q hq =>
    (congrArg norm ((aux_sym_9066 j hy).val ⟨q, hq⟩)).trans_le ((norm_le_pi_norm y _).trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨A, b, aux_sym_3389, hb⟩ := aux_sym_5026 L _ g f (e' + a) C pr (of_mvpoly_complex_lem_61 aux_lem_25322 aux_sym_6713) fun y hy g1 => ⟨by
    obtain ⟨x, t, aux_sym_2926⟩ := (H y hy g1).2
    have V := (aux_sym_9066 j hy).aux_sym_2124 (NormedField.toAbsoluteValue ℂ)
    have := aux_sym_2926 c₀ w _ (le_add_of_nonneg_right (norm_nonneg y)) fun a => ⟨S.mem a, le y hy _ (hL (S.mem' _ a))⟩
    rw [u0, S.aux_sym_62, show aux_sym_4028 y 1 = 1 from V.one, one_pow, one_pow, mul_one, mul_one] at this
    rw [pow_add, ← mul_assoc]
    exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (V.nn _) (le y hy _ (hL (S.aux_sym_6734 fun a => (t.1 a).1))) a)
      (by positivity)), (H y hy g1).1⟩
  let τ := {t : Set L × (Fin s → L) × (Fin s → L) × ι // AuxNs149 δ L₀ n (Subtype.val '' t.1) (t.2.1 ·) (t.2.2.1 ·)}
  let G : τ → K := fun t => u t.1.2.2.2 ^ k * aux_sym_2727 δ (t.1.2.2.1 ·) ^ e * (aux_sym_2727 δ (t.1.2.1 ·))⁻¹ ^ a
  have m1 := fun t : τ => r1 _ (S.aux_sym_6734 fun a => mono n.zero_le (t.2.m a).2.1)
  have aux_sym_1112 := fun t : τ => S.aux_sym_6734 fun a => (t.2.m a).1
  have aux_sym_9946 := fun t : τ => r1 _ (S.inv' _ _ (aux_sym_1112 t))
  have aux_sym_3185 := fun t : τ => mul_mem (pow_mem (aux_lem_22892 (u t.1.2.2.2).2) k) (pow_mem (m1 t) e)
  obtain ⟨z, aux_sym_7014, z0, r, aux_sym_6612, hz⟩ := aux_sym_4711 L τ (fun a => j a) A b (fun t => aux_sym_5331 L (G t)) (fun t => t.1.1) (by
    obtain ⟨y, hy, aux_sym_8407, f1⟩ := nz b aux_sym_3389
    exact of_mvpoly_complex_lem_61 hy fun c => f1 (by rw [(hb y hy aux_sym_8407).2, c, zero_div])) aux_sym_3389 fun t => by
      obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := ib L _ (A * MvPolynomial.map (algebraMap ℚ ℂ) (aux_sym_5331 L (G t))) b t.1.1 pr aux_sym_3389 fun B =>
        ⟨C * max 1 B ^ e' * max 1 B ^ a, fun y hy aux_sym_8407 hB => by
          obtain ⟨x, aux_sym_4382, aux_sym_2926⟩ := (H y hy (hb y hy aux_sym_8407).1).2
          have V := (aux_sym_9066 j hy).aux_sym_2124 (NormedField.toAbsoluteValue ℂ)
          have hB' : ∀ q ∈ Subtype.val '' t.1.1, aux_sym_4028 y q ≤ max 1 B := by
            rintro _ ⟨q, hq, rfl⟩
            exact (congrArg norm ((aux_sym_9066 j hy).val q)).trans_le ((hB q hq).trans (le_max_right _ _))
          obtain ⟨f1, f2⟩ := S.prod_eq_lem_19 V r1 (fun a => x a ∉ Subtype.val '' t.1.1) fun a => (aux_sym_4382.1 a).1
          have aux_sym_2616 := hB' _ (t.2.aux_sym_4537 _ fun a => ⟨f1 a, by split_ifs with c; exacts [c, t.2.sg _ (aux_sym_4382.1 a).1 c]⟩)
          rw [div_eq_mul_inv, show aux_sym_4028 y _ = _ from V.mul _ (r1 _ (S.aux_sym_6734 f1)) _ (aux_sym_9946 t)] at aux_sym_2616
          have aux_sym_9157 := (mul_le_mul_of_nonneg_right (f2.trans_le (mul_le_of_le_one_left (V.nn _) (Finset.prod_le_one₀
            (fun a _ => by split_ifs <;> positivity) fun a _ => by
              split_ifs; exacts [le_rfl, pow_le_one₀ (V.nn _) (aux_sym_4382.1 a).2]))) (V.nn _)).trans aux_sym_2616
          rw [map_mul, aux_lem_7174, mul_div_right_comm, ← (hb y hy aux_sym_8407).2, norm_mul, show ‖ev y (G t)‖ = _ from
            V.mul _ (aux_sym_3185 t) _ (pow_mem (aux_sym_9946 t) a), V.mul _ (pow_mem (aux_lem_22892 (u _).2) k) _ (pow_mem (m1 t) e), V.pow (aux_lem_22892 (u _).2),
            V.pow (m1 t), V.pow (aux_sym_9946 t), ← mul_assoc, ← mul_assoc]
          refine (mul_le_mul_of_nonneg_right (aux_sym_2926 _ _ _ (le_max_left 1 B) fun a => ⟨(t.2.m a).2.1, hB' _ (t.2.m a).2.2⟩)
            (pow_nonneg (V.nn _) a)).trans ?_
          rw [mul_assoc, ← mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (V.nn _) (V.nn _)) aux_sym_9157 a) (by positivity)⟩
      exact ⟨Q, aux_sym_1323, fun y hy aux_sym_8407 => by have := aux_sym_1492 y hy aux_sym_8407; rwa [map_mul, aux_lem_7174] at this⟩
  obtain ⟨z, rfl⟩ : z ∈ j.fieldRange := (Subfield.closure_le.2 (by rintro _ ⟨a, rfl⟩; exact ⟨_, rfl⟩)) aux_sym_7014
  refine ⟨z, r, fun c => z0 (by rw [c, map_zero]), aux_sym_6612, fun R x x₁ c o => ?_⟩
  have := hz ⟨(R, x, x₁, c), o⟩
  rw [Set.image_eq_range] at this
  obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := mvpoly_poly_eq_zero_lem_27 this
  refine ⟨Q, aux_sym_1323, j.injective ?_⟩
  rw [Polynomial.hom_eval₂, map_zero, map_mul, map_pow, ← aux_sym_1492]
  congr 1
  exacts [RingHom.ext fun P => (aux_sym_2832.aux_sym_7288.aux_sym_5461 j.toRatAlgHom _ P).symm,
    congrArg (j z * · ^ r) (eq_of_ring_hom_complex_lem_50 j (mul_mem (aux_sym_3185 ⟨(R, x, x₁, c), o⟩) (pow_mem (aux_sym_9946 ⟨(R, x, x₁, c), o⟩) a))).symm]

end aux_sym_6671.Z.aux_sym_3900
