import Proofs.Scheme.SchemeNumberFieldMvpolyMem
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEqZero4

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix NumberField IntermediateField

def ringHomPrimeNormDef_3 (δ u : aux_sym_7787) (v : Set aux_sym_7787) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : aux_sym_7787 →+* PadicAlgCl p),
  ‖ι δ‖ = 1 → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def ringHomPrimeNormDef_5 (K : intermediateFieldDef_13) (δ z : aux_sym_7787) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : aux_sym_7787 →+* PadicAlgCl p) (γ : auxDef_1946 K),
  ‖ι δ‖ = 1 → ringHomPrimeNormDef_6 ι 1 γ.1 → γ.1 z = z

structure AuxNs5881.aux_decl_507 {g k m : ℕ} (c : AuxNs5881 g k m) (K : intermediateFieldDef_13) (δ : aux_sym_7787) :
    Prop where
  aux_sym_5199 : ∀ a b : auxDef_246 (Fin g) 8, ringHomPrimeNormDef_3 δ (c.aux_sym_1156 a) (c.aux_sym_1156 '' {b' | ∃ t,
    auxDef_12637 b' = auxDef_12637 b + 2 • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t,
    auxDef_12637 l = (4 * aux_sym_608 g k) • (auxDef_12637 a + k • t) →
    ∀ i j, ringHomPrimeNormDef_5 K δ (c.value i l / c.value j l)

end AuxNs4304

end

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

def primeDef_155 {p g : ℕ} [Fact p.Prime] (ι : auxDef_6726 →+* PadicAlgCl p) (y : auxDef_246 (Fin g) 8 →
    auxDef_6726) : Prop :=
  ∀ a b : auxDef_246 (Fin g) 8, ∃ b' t, auxDef_12637 b' = auxDef_12637 b + 2 • t ∧ y b' ≠ 0 ∧
    ‖ι (y a)‖ ≤ ‖ι (y b')‖

private theorem norm_iff_of_ring_hom_prime_lem_2 {p g : ℕ} [Fact p.Prime] {ι : auxDef_6726 →+* PadicAlgCl p}
    {y : auxDef_246 (Fin g) 8 → auxDef_6726} : primeDef_155 ι y ↔
    ∀ b : auxDef_246 (Fin g) 8, ∃ b',
      (∃ l, 4 • (auxDef_9866 b' - auxDef_9866 b) = aux_sym_1429 l) ∧ y b' ≠ 0 ∧ ∀ a,
      ‖ι (y a)‖ ≤ ‖ι (y b')‖ := by
  have one (u v : ℕ) (t : ℤ) : (u : ℤ) = v + 2 • t ↔ 4 • ((u : ℝ) / (8 : ℕ) - v / (8 : ℕ)) = t := by
    rw [← Int.cast_inj (α := ℝ)]
    simp only [nsmul_eq_mul]
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have aux_sym_3679 (b b' : auxDef_246 (Fin g) 8) (t) :
    auxDef_12637 b' = auxDef_12637 b + 2 • t ↔
    4 • (auxDef_9866 b' - auxDef_9866 b) = aux_sym_1429 t := by
    simp only [Prod.ext_iff, funext_iff]
    exact and_congr (forall_congr' fun i => one _ _ _) (forall_congr' fun i => one _ _ _)
  refine ⟨fun h b => ?_, fun h a b => ?_⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
    obtain ⟨c, t, q, z, le⟩ := h a b
    exact ⟨c, ⟨t, (aux_sym_3679 b c t).1 q⟩, z, fun a' => (ha a').trans le⟩
  · obtain ⟨c, ⟨t, q⟩, z, le⟩ := h b
    exact ⟨c, t, (aux_sym_3679 b c t).2 q, z, le a⟩

theorem AuxNs4899.aux_iff_lem_128 {K : intermediateFieldDef_80} [NumberField K] {A : SchemeStruct7 K}
    {e : auxDef_6726 →+* ℂ} {g k : ℕ}
    (F : AuxNs4899 A e g) {Ω} {y : auxDef_246 (Fin g) 8 →
      auxDef_6726} (k₀ : k ≠ 0) (cover : AuxNs769 F.exp.ker Ω k)
    (rep : AuxNs352 e y (aux_sym_1156 8 Ω)) {w : auxDef_10727 K} (odd : ¬ auxDef_4115 w 2) :
    auxDef_2373 A w ↔ ∀ E : aux_decl_879 w, primeDef_155 E.e y ∧ ∀ s : auxDef_1946 K,
      ringHomPrimeNormDef_6 E.e 1 s.1 →
      ∀ P : algHomDef_172 A, 4 • P = 0 → s • P = P := by
  obtain ⟨s, N, N₀, low, up⟩ := cover
  obtain ⟨κ, aux_sym_6518, hy⟩ := rep
  simp only [norm_iff_of_ring_hom_prime_lem_2]
  obtain ⟨ε, hε⟩ := AuxNs3220.eq_of_ring_hom_complex_lem_62 e
  obtain ⟨P, hP⟩ := s.complex_eq_lem_496
  let j : auxDef_5114 (Fin g) →+ AuxNs4048.ringHomAlgHomComplexDef_26 (AuxNs4048.auxDef_3296 A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ matrixComplexDef_131 Ω a) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ :=
    AuxNs4048.number_field_eq_of_matrix_complex_lem (A := AuxNs4048.auxDef_3296 A) (j := j) ⟨F.dim_eq, s,
    ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact aux_iff_lem_1042.2 ⟨_, P.injective (by
        rw [hP]; exact q.symm.trans (AuxNs4048.complex_eq_of_matrix_lem_21 _
          l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := aux_iff_lem_1042.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2,
        (AuxNs4048.complex_eq_of_matrix_lem_21 _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩, N₀, hj⟩ hε
  have point (c : auxDef_246 (Fin g) 8) :
    aux_sym_10426 (auxDef_8180 c) = auxDef_9866 c := by
      ext <;> simp [auxDef_9866, aux_sym_10426, auxDef_8180]
  have value (c) : κ * e (y c) = X.c * e (X.θ (auxDef_8180 c)) :=
    (congrFun hy c).symm.trans (point c ▸ X.aux_sym_5355.aux_sym_5344 (auxDef_8180 c) :)
  have c₀ : X.c ≠ 0 := (aux_ne_zero_lem_279 X.aux_sym_5355 0).elim fun _ => left_ne_zero_of_mul
  have aux_sym_3679 (c c' : auxDef_246 (Fin g) 8) :
    4 • (auxDef_8180 c' - auxDef_8180 c) ∈ auxDef_6338 _ ↔ ∃ l,
    4 • (auxDef_9866 c' - auxDef_9866 c) = aux_sym_1429 l := by
    rw [aux_iff_lem_353,
      show aux_sym_10426 (4 • (auxDef_8180 c' - auxDef_8180 c)) = 4 • (auxDef_9866
      c' - auxDef_9866 c) by
        ext <;> simp [auxDef_9866, aux_sym_10426, auxDef_8180]]
  have aux_sym_3308 (E : aux_decl_879 w) (m : ℕ) : auxDef_4115 w m ↔ E.p ∣ m :=
    (AuxNs6421.aux_iff_lem_1166 ⟨E.p, E.e, E.above⟩ _).trans Int.natCast_dvd_natCast
  have key (E : aux_decl_879 w) :=
    aux_iff_lem_1325 (ι := E.e) b (fun q => odd ((aux_sym_3308 E 2).2 q.dvd)) (r := 8)
    (by decide) dvd_rfl
  refine ⟨fun h E => ?_, fun h γ ⟨E, f⟩ m R o => (key E).2 ⟨(h E).2, fun c =>
    ((h E).1 c).imp fun c' q =>
    ⟨(aux_sym_3679 c c').2 q.1, norm_ne_zero_of_ring_hom_prime_lem_3 _ aux_sym_6518 value q.2⟩⟩ γ f m R fun d => o ((aux_sym_3308 E m).2 d)⟩
  obtain ⟨four, aux_sym_6859⟩ := (key E).1 fun γ f m R o => h γ ⟨E, f⟩ m R fun d => o ((aux_sym_3308 E m).1 d)
  exact ⟨fun c => (aux_sym_6859 c).imp fun c' q =>
    ⟨(aux_sym_3679 c c').1 q.1, norm_ne_zero_of_ring_hom_prime_lem_3 E.e c₀ (fun a => (value a).symm) q.2⟩, four⟩

end AuxNs4304

end

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {g k m n : ℕ} {K : intermediateFieldDef_13}

def AuxNs5881.AuxNs5938 (c : AuxNs5881 g k m) (γ : RingAut aux_sym_7787) : Prop :=
  ∀ l, ∀ a ∈ c.classes, ∀ t, auxDef_12637 l = (4 * aux_sym_608 g k) • (auxDef_12637 a + k • t) →
    ∀ i j, γ (c.value i l / c.value j l) = c.value i l / c.value j l

theorem AuxNs5881.AuxNs91.aux_lem_18434 [NumberField K] {c : AuxNs5881 g k m} (v : c.AuxNs91 K n) :
    ∃ A : SchemeStruct7 K, auxDef_10826 A = g ∧ c.AuxNs566 A ∧ ∀ w, ¬ auxDef_4115 w 2 →
      (auxDef_2373 A w ↔
      ∀ E : aux_decl_879 w, primeDef_155 E.e c.aux_sym_1156 ∧ ∀ s : auxDef_1946 K, ringHomPrimeNormDef_6 E.e 1 s.1 →
        c.AuxNs5938 s.1) := by
  obtain ⟨e, Ω, κ, h_step_54887, aux_sym_6518, table⟩ := v.aux_sym_6334
  have k₀ := v.ne_zero
  have M₀ : aux_sym_608 g k ≠ 0 := by
    unfold aux_sym_608 auxDef_1742
    positivity
  have := NeZero.mk (show 16 * k * aux_sym_608 g k ≠ 0 by positivity)
  have := NeZero.mk (show 4 * k ≠ 0 by positivity)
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
  have aux_sym_2168 (l x) (hl : auxDef_12637 l = (4 * aux_sym_608 g k) • x) : ∃ R : algHomDef_172 A,
      AuxNs3789.ringHomDef_94 A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • auxDef_1591 g x))) ∧
        ∀ γ : auxDef_1946 K, γ • R = R ↔
        ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
    have M₁ : (aux_sym_608 g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    have y := h_step_3980 l (a := (4 : ℝ)⁻¹ • auxDef_1591 g x) (by
      rw [aux_decl_185, hl, show aux_sym_1429 (_ • x) = _ • auxDef_1591 g x from map_nsmul (auxDef_1591 g) _ _]
      match_scalars
      field_simp
      norm_num)
    exact (aux_sym_3431 _ _ y).imp fun R hR => ⟨hR, fun γ => aux_sym_7594 R _ γ ((coord R _ _ hR).2 y)⟩
  refine ⟨A, F.dim_eq, ⟨ch, (coord 0 _ 0 (by simp)).2 aux_sym_7083, fun y => ?_⟩, fun w odd =>
    (F.aux_iff_lem_128 k₀ ⟨h_step_54887, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_, fun z q => ?_⟩ ⟨κ,
      aux_sym_6518, funext hy⟩
      odd).trans (forall_congr' fun E => and_congr_right' (forall₂_congr fun γ _ =>
        ⟨fun four l a ha t hl => ?_, fun aux_sym_5096 Q hQ => ?_⟩))⟩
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
  · obtain ⟨R, hR, iff⟩ := aux_sym_2168 l _ hl
    refine (iff γ).1 (four R (inj ?_))
    rw [map_nsmul, hR, ← map_nsmul, ← map_nsmul, ← map_nsmul, map_zero,
      show ∀ x : auxDef_5114 (Fin g), 4 • (4 : ℝ)⁻¹ • x = x from fun x => by module]
    exact (ker _).2 ((mem _).2 ((QuotientAddGroup.eq_zero_iff _).2
      ⟨_, AddSubgroup.subset_closure ⟨a, ha, t, rfl⟩, rfl⟩))
  · have all : ∀ l ∈ c.aux_decl_422, ∃ R : algHomDef_172 A,
        AuxNs3789.ringHomDef_94 A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • auxDef_1591 g l))) ∧ γ • R = R :=
          fun l hl => by
      induction hl using AddSubgroup.closure_induction with
      | mem _ q =>
        obtain ⟨a, ha, t, rfl⟩ := q
        obtain ⟨r, hr⟩ :=
          aux_eq_lem_2996 (m := 4 * k) (auxDef_12637 a + k • t)
        obtain ⟨u, hu⟩ := hr 0
        rw [show auxDef_12637 (0 : auxDef_246 (Fin g) (4 * k)) = 0 from rfl, zero_add,
          zero_add] at hu
        obtain ⟨l, hl⟩ :=
          aux_eq_lem_14530 (s := 4 * aux_sym_608 g k) (t := 16 * k * aux_sym_608 g k) (by
            positivity)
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
theorem AuxNs6453.aux_lem_30702 {A B : SchemeStruct7 K} (i : AuxNs6453 A B) {w : auxDef_10727 K}
    (h : auxDef_2373 B w) : auxDef_2373 A w := by
  obtain ⟨f, φ, hφ⟩ := i
  intro γ u n P o z
  have e := congrArg AuxNs3789.aux_sym_4280 (h γ u n (φ P) o (by rw [← map_nsmul, z, map_zero]))
  change schemeRingHomDef_12 _ (ring_hom_alg_hom_eq_lem γ) ≫ (φ P).aux_sym_4280 = _ at e
  rw [hφ, ← Category.assoc] at e
  exact (cancel_mono f.hom).1 e

theorem AuxNs5881.AuxNs91.aux_iff_lem_128 [NumberField K] {c : AuxNs5881 g k m} (v : c.AuxNs91 K n)
    {A : SchemeStruct7 K}
    (d : c.AuxNs566 A) (w : auxDef_10727 K) (h : ¬ auxDef_4115 w 2) : auxDef_2373 A w ↔
      ∀ E : aux_decl_879 w, primeDef_155 E.e c.aux_sym_1156 ∧ ∀ s : auxDef_1946 K, ringHomPrimeNormDef_6 E.e 1 s.1 →
        c.AuxNs5938 s.1 := by
  obtain ⟨B, -, ⟨b, b₀, hb⟩, good⟩ := v.aux_lem_18434
  obtain ⟨a, a₀, ha⟩ := d
  exact Iff.trans ⟨(aux_lem_10412 b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).aux_lem_30702,
    (aux_lem_10412 a b (fun y => (ha y).trans (hb y).symm) a₀ b₀).aux_lem_30702⟩ (good w h)

end AuxNs4304

end

section

open aux_sym_4781 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs92
namespace AuxNs4304

open NumberField IntermediateField

section
variable {K : intermediateFieldDef_13} [NumberField K] {g k m n : ℕ} {c : AuxNs5881 g k m}
    {A : SchemeStruct7 K}

omit [NumberField K] in
theorem norm_iff_lem_2 {w : auxDef_10727 K} (E : aux_decl_879 w) (x : 𝓞 K) :
    ‖E.e (x : K)‖ = 1 ↔ x ∉ w.asIdeal := by
  rw [E.above, not_lt]
  exact ⟨fun h => h.ge,
    le_antisymm (aux_sym_9762.norm_le_lem_302 (E.e.comp (algebraMap K aux_sym_7787)) x)⟩

theorem AuxNs5881.AuxNs91.aux_iff_lem_1946 (v : c.AuxNs91 K n) (d : c.AuxNs566 A) (x : 𝓞 K) :
    c.aux_decl_507 K ((2 * x : 𝓞 K) : K) ↔ ∀ (w : auxDef_10727 K) (E : aux_decl_879 w),
      ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 → auxDef_2373 A w := by
  have odd {w : auxDef_10727 K} (E : aux_decl_879 w) (h : ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1) :
    ¬ auxDef_4115 w 2 := fun o =>
    (norm_iff_lem_2 E _).1 h (w.asIdeal.mul_mem_right x (by simpa [auxDef_4115] using o))
  refine ⟨fun h w E u => (v.aux_iff_lem_128 d w (odd E u)).2 fun E' => ?_, fun h => ?_⟩
  · replace u := (norm_iff_lem_2 E' _).2 ((norm_iff_lem_2 E _).1 u)
    refine ⟨fun a b => ?_, fun s f l a ha t e i j => h.fixed l a ha t e i j E'.p E'.e s u f⟩
    obtain ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩ := h.aux_sym_5199 a b E'.p E'.e u
    exact ⟨b', t, e, o⟩
  have key (p : ℕ) [Fact p.Prime] (ι : aux_sym_7787 →+* PadicAlgCl p) (u : ‖ι ((2 * x : 𝓞 K) : K)‖ = 1) :=
    let E : aux_decl_879 (aux_sym_9762.idealAlgHomNormDef_2 (ι.comp (algebraMap K aux_sym_7787))) :=
      ⟨p, ι, fun _ => Iff.rfl⟩
    (v.aux_iff_lem_128 d _ (odd E u)).1 (h _ E u) E
  refine ⟨fun a b p _ ι u => ?_, fun l a ha t e i j p _ ι s u f => (key p ι u).2 s f l a ha t e i j⟩
  obtain ⟨b', t, e, o⟩ := (key p ι u).1 a b
  exact ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩

end

end AuxNs4304

end
