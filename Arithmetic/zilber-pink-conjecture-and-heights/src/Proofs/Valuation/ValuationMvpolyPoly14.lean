import Proofs.IntermediateField.IntermediateFieldValuationDerivation69
import Proofs.MvPolynomial.MvpolyPolyMatrix209

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7922
open aux_sym_6671.AuxNs462.T aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 aux_sym_6671.AuxNs64 MvPolynomial

theorem aux_sym_5325 : auxDef_9884 := fun T => ⟨fun _ => aux_lem_25856, poly_ring_hom_eq_lem T, fun s g h => by
  have k : ∀ s : ℂˣ, s.1 ∈ aux_sym_4014 → ∃ Φ : T.R →ₐ[aux_sym_4014] T.R, ∀ x f, T.ev x (Φ f) = T.ev (s • x) f := fun s h =>
    ⟨((Polynomial.aeval (algebraMap aux_sym_4014 T.R ⟨s, h⟩)).restrictScalars aux_sym_4014).comp T.aux_sym_9676, fun x f => by
      simpa [ring_hom_complex_eq_lem_5] using (Polynomial.eval₂_at_apply (p := T.aux_sym_9676 f) (T.ev x : T.R →+* ℂ) (algebraMap aux_sym_4014 T.R ⟨s, h⟩)).symm⟩
  obtain ⟨Φ, a⟩ := k s h
  obtain ⟨Ψ, b⟩ := k s⁻¹ (by simpa using h)
  exact ⟨(AlgEquiv.ofAlgHom Φ Ψ (AlgHom.ext fun f => aux_eq_lem_11073 fun x => by simp [a, b]) (AlgHom.ext fun f => aux_eq_lem_11073 fun x => by
    simp [a, b])).trans (T.ρ g⁻¹), fun x f => (aux_eq_lem_303 _ _ _).trans (by rw [inv_inv]; exact a _ _)⟩⟩
theorem aux_sym_8261 : aux_sym_2654 := fun T m V p ⟨hp, K, π, s, _, h⟩ => ⟨h.aux_sym_3533, fun f => ⟨h.den hp f, h.aux_sym_8261, fun i => by
  classical
  by_cases aux_sym_1305 : f = 0
  · exact ⟨1, fun w _ _ => by simp [aux_sym_1305]⟩
  obtain ⟨P, a, b, c⟩ := m.aux_decl_124 f
  have aux_sym_10311 := fun n => h.aux_decl_130 (c n).1 ((c n).2 (integralClosure (m.A V ⊤) T.R).toSubring fun g r => m.aux_lem_26099 r i)
  have top : (⟨_, aux_sym_10311 P.natDegree⟩ : m.A V ⊤) ∉ m.aux_sym_251 V ⊤ := fun z => (Ideal.ne_top_iff_one _).1 h.aux_sym_9431.ne_top
    ((Subtype.ext a.coeff_natDegree : (⟨_, aux_sym_10311 P.natDegree⟩ : m.A V ⊤) = 1) ▸ z)
  have ex : ∃ n, (⟨_, aux_sym_10311 n⟩ : m.A V ⊤) ∉ m.aux_sym_251 V ⊤ := ⟨_, top⟩
  obtain ⟨j, aux_sym_7167, aux_sym_4350⟩ : ∃ j, (⟨_, aux_sym_10311 j⟩ : m.A V ⊤) ∉ m.aux_sym_251 V ⊤ ∧ ∀ n < j, (⟨_, aux_sym_10311 n⟩ : m.A V ⊤) ∈ m.aux_sym_251 V ⊤ :=
    ⟨_, Nat.find_spec ex, fun _ l => not_not.1 (Nat.find_min ex l)⟩
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le (not_lt.1 (mt (aux_sym_4350 _) top))
  rw [Polynomial.eval_eq_sum_range, e, add_assoc, Finset.sum_range_add, add_eq_zero_iff_eq_neg] at b
  choose N hN using fun n : Fin j => show (⟨_, aux_sym_10311 n⟩ : m.A V ⊤) ∈ (Ideal.span {(p : m.A V ⊤)}).radical by
    rw [Ideal.radical_eq_sInf]
    exact Ideal.mem_sInf.2 fun {q} ⟨l, _⟩ => h.aux_sym_2810 hp q (l (Ideal.subset_span rfl)) (aux_sym_4350 n n.2)
  refine ⟨j * ∑ n, N n, fun w u l => ?_⟩
  have z : 0 < w.valuation (T.ι f) := by simpa [zero_lt_iff] using aux_sym_1305
  have le := fun a => (w.valuation_le_one_iff _).2 (u a).1
  have u1 : w.valuation (T.ι (P.coeff (j + 0) * f ^ (j + 0))) = w.valuation (T.ι f) ^ j := by
    rw [add_zero, map_mul, map_mul, u.aux_sym_303 aux_sym_7167, one_mul, map_pow, map_pow]
  have e2 := congrArg (fun y => w.valuation (T.ι y)) b
  simp only [map_neg, Valuation.map_neg, map_sum] at e2
  rw [Valuation.map_sum_eq_of_lt _ (Finset.mem_range.2 k.succ_pos) fun n r => by
    rw [u1, map_mul, map_mul, map_pow, map_pow]
    exact (mul_le_of_le_one_left' (le ⟨_, aux_sym_10311 _⟩)).trans_lt (pow_lt_pow_right_of_lt_one₀ z l (by simp at r; omega)), u1] at e2
  by_contra! q
  refine (Valuation.map_sum_lt _ (pow_pos z j).ne' fun n r => lt_of_pow_lt_pow_left₀ (∑ n, N n) zero_le ?_).ne e2
  obtain ⟨d, t⟩ := Ideal.mem_span_singleton.1 (hN ⟨n, Finset.mem_range.1 r⟩)
  replace t : P.coeff n ^ _ = p * d.1 := congrArg Subtype.val t
  rw [← pow_mul, map_mul, map_mul, map_pow, map_pow]
  refine ((pow_le_pow_left₀ zero_le (mul_le_of_le_one_right' (pow_le_one' l.le _)) _).trans ((pow_le_pow_of_le_one zero_le (le ⟨_, aux_sym_10311 n⟩)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨n, Finset.mem_range.1 r⟩))).trans ?_)).trans_lt q
  rw [← map_pow, ← map_pow, t, map_mul, map_mul, map_natCast]
  exact mul_le_of_le_one_right' (le d)⟩, fun w u => h.val u⟩
theorem aux_decl_202 : auxDef_595 := fun _ _ _ _ ⟨hp, _, _, _, _, h⟩ _ => ⟨fun o l e _ a _ => h.aux_decl_202 hp o l e a, fun l _ _ => h.aux_mem_lem_1923 l⟩
theorem aux_sym_939 : auxDef_3080 := fun _ _ _ _ ⟨hp, _, _, _, _, h⟩ _ => h.aux_sym_939 hp
theorem star : auxDef_13006 := fun _ _ _ _ ⟨hp, _, _, _, _, h⟩ _ _ _ _ l e a b c d i j k _ => h.star hp l e a b c d i j k
theorem aux_lem_1706 : complexDef_114 := fun T m m' V p g ⟨hp, _, _, _, _, h⟩ k => ⟨fun x c => complex_iff_lem_33.2 (by
    simpa only [RingHom.coe_coe, aux_eq_lem_303, inv_inv] using h.aux_sym_5619 hp k (T.ev x : T.R →+* ℂ) V (fun c => by simp) c.1 c.2),
  fun w u => h.aux_sym_5619 hp k T.ι w u.aux_sym_2745 (fun i => (u ⟨_, m.aux_mem_lem_1810 V i⟩).1) (h.aux_eq_lem_5128 u)⟩
theorem aux_sym_969 : auxDef_11297 := fun T m m' V p g A A' can d d' le le' aux_sym_4369 et' c c' k => by
  have aux_sym_5336 : ∀ x, m.aux_sym_3628 V x → ∃ s : ℂˣ, m'.aux_sym_3628 V (s • g • x) := fun x a => (k x).1 ⟨1, by simpa using a⟩
  have aux_sym_5555 : ∀ x, m'.aux_sym_3628 V x → ∃ s : ℂˣ, m.aux_sym_3628 V (s • g⁻¹ • x) := fun x a => (k _).2 ⟨1, by simpa using a⟩
  have aux_sym_8407 := (aux_lem_1706 T m m' V p g d fun x _ => aux_sym_5336 x).2
  have aux_sym_6691 := (aux_lem_1706 T m' m V p g⁻¹ d' fun x _ => aux_sym_5555 x).2
  obtain ⟨-, _, _, _, -, h⟩ := d
  obtain ⟨-, _, _, _, -, h'⟩ := d'
  have a := h.aux_sym_6640 can h' le aux_sym_4369 c aux_sym_8407
  have b := h'.aux_sym_6640 can h le' et' (by simpa using c') aux_sym_6691
  exact aux_lem_32542 a (by simpa using b) (fun x t => of_complex_lem_314 a (by simpa using b) t (aux_sym_5336 x t).choose_spec)
    fun x t => of_complex_lem_314 b a t (aux_sym_5555 x t).choose_spec
theorem aux_sym_6318 : primeComplexDef_2 := fun T m m' V K π s π' s' p g can hp d d' h h' A _ le le' aux_sym_4369 et' =>
  aux_sym_969 T m m' V p g A _ can ⟨hp, K, π, s, d, h⟩ ⟨hp, K, π', s', d', h'⟩ le le' aux_sym_4369 et' (fun a r => le' ⟨a, r, rfl⟩) (by
    rintro _ ⟨a, r, rfl⟩; simpa [mul_assoc] using le r)

section
variable {P Q : ℕ → ValuationSubring ℂ → Prop}
theorem of_prime_lem_133 (h : aux_sym_3372 P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) : aux_sym_3372 Q :=
  h.imp fun _ a => ⟨a.1, fun p b c V d => k p V b d (a.2 p b c V d)⟩
theorem aux_lem_20271 (k : ∀ p V, P p V) : aux_sym_3372 P := ⟨1, one_pos, fun p _ _ V _ => k p V⟩
theorem aux_lem_9917 (h : aux_sym_3372 P) (k : aux_sym_3372 Q) : aux_sym_3372 fun p V => P p V ∧ Q p V :=
  let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l => ⟨b p i (mt (·.mul_right N) j) V l, d p i (mt (·.mul_left M) j) V l⟩⟩
theorem of_complex_lem_823 {ι : Type} [Finite ι] {P : ι → ℕ → ValuationSubring ℂ → Prop} (h : ∀ i, aux_sym_3372 (P i)) : aux_sym_3372 fun p V => ∀ i, P i p V := by
  haveI := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l⟩
theorem aux_mem_lem_463 {c : ℂ} (h : IsAlgebraic ℚ c) : aux_sym_3372 fun _ V => c ∈ V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine ⟨d.natAbs, Int.natAbs_pos.2 d0, fun p a b V l => ?_⟩
  have := (V.valuation_le_one_iff _).2 (aux_sym_9078.aux_sym_6397.aux_lem_19358 V (i.smul d.sign))
  rwa [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, map_mul, Int.cast_natCast, aux_eq_lem_5114 V a l b, one_mul,
    V.valuation_le_one_iff] at this
variable {T : aux_sym_6157} (m : T.aux_sym_6412)
theorem aux_mem_lem_336 {f : T.R} (h : f ∈ T.aux_sym_35 m.Γ) : aux_sym_3372 fun _ V => f ∈ m.A V ⊤ := by
  replace h := (m.full f).1 h
  induction h using Algebra.adjoin_induction with
  | mem x a => exact aux_lem_20271 fun _ _ => Subring.subset_closure (.inr a)
  | algebraMap c => exact of_prime_lem_133 (aux_mem_lem_463 (mem_algebraicClosure_iff.1 c.2)) fun _ _ _ _ => m.aux_sym_3826
  | add a b _ _ i j => exact of_prime_lem_133 (aux_lem_9917 i j) fun _ _ _ _ k => add_mem k.1 k.2
  | mul a b _ _ i j => exact of_prime_lem_133 (aux_lem_9917 i j) fun _ _ _ _ k => mul_mem k.1 k.2
theorem aux_lem_902 (f : T.R) : aux_sym_3372 fun _ V => IsIntegral (m.A V ⊤) f :=
  let ⟨P, a, b, c⟩ := m.aux_decl_124 f
  of_prime_lem_133 (of_complex_lem_823 fun n : P.support => aux_mem_lem_336 m (c n).1) fun _ _ _ _ k => of_poly_subring_lem _ a (fun n => by
    by_cases q : n ∈ P.support
    exacts [k ⟨n, q⟩, Polynomial.notMem_support_iff.1 q ▸ zero_mem _]) b
theorem aux_lem_24251 (m' : T.aux_sym_6412) (g : T.G) : aux_sym_3372 fun _ V => (∀ j, IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j))) ∧ ∀ x, m.aux_sym_3628 V x → m'.aux_sym_3628 V (g • x) := by
  obtain ⟨A, l, fx⟩ := m.aux_lem_22754 fun c : m'.χ => T.ρ g⁻¹ (m'.aux_sym_176 c)
  choose N hN using fun c : m.χ => m.aux_sym_6549 l.op _ (Set.range_subset_iff.2 fx) (aux_sym_4831 A).one_mem (fun x q => by
    obtain ⟨c, k, n⟩ := ((m'.aux_sym_8060 _).1 ⟨g • x, rfl⟩).1
    exact absurd (by simpa only [RingHom.coe_coe, aux_eq_lem_303, inv_inv] using q _ ⟨⟨c, k⟩, rfl⟩) ((m'.aux_lem_6059 (T.ev (g • x) : T.R →+* ℂ)).2 n)) c.2
  choose a ha using fun c => Ideal.mem_span_range_iff_exists_fun.1 (hN c)
  refine of_prime_lem_133 (aux_lem_9917 (of_complex_lem_823 fun j => aux_lem_902 m _) (of_complex_lem_823 fun c => of_complex_lem_823 fun c' => aux_lem_902 m (a c c'))) fun p V _ _ ⟨i, j⟩ =>
    ⟨i, fun x ⟨z, c, k, u⟩ => ?_⟩
  have v := fun f => m.aux_mem_lem_276 (f := f) (K := ⊤) (T.ev x : T.R →+* ℂ) V (m.aux_mem_lem_930 z)
  have z' : ∀ j, T.ev (g • x) (m'.z j) ∈ V := fun j => by simpa only [RingHom.coe_coe, aux_eq_lem_303, inv_inv] using v _ (i j)
  refine ⟨z', by_contra fun n => ?_⟩
  have := congrArg (fun y => V.valuation (T.ev x y)) (ha ⟨c, k⟩)
  simp only [mul_one, map_pow, u, one_pow, map_sum, map_mul (T.ev x), aux_eq_lem_303, inv_inv] at this
  exact (Valuation.map_sum_lt _ one_ne_zero fun c' _ => (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right
    ((V.valuation_le_one_iff _).2 (v _ (j _ c'))) zero_le (lt_of_le_of_ne ((V.valuation_le_one_iff _).2
      (m'.aux_mem_lem_930 (K := ⊤) z' _ (m'.aux_mem_lem_1651 V _))) fun e => n ⟨_, c'.2, e⟩))).ne this
theorem submodule_mem_of_complex_lem {S : Set T.R} {f : T.R} (h : (T.ev · f) ∈ Submodule.span ℂ ((fun f x => T.ev x f) '' S)) : f ∈ Submodule.span aux_sym_4014 S := by
  obtain ⟨b, -, e, i⟩ := exists_linearIndependent aux_sym_4014 S
  rw [← e]
  by_contra n
  refine (T.ind _ (LinearIndepOn.id_insert i n)).notMem_span_of_insert (mt (Submodule.subset_span ·) n) (Submodule.span_le.2 ?_ h)
  rintro _ ⟨a, r, rfl⟩
  exact (Submodule.span_le (p := ((Submodule.span ℂ ((fun f x => T.ev x f) '' b)).restrictScalars aux_sym_4014).comap (LinearMap.pi fun x => (T.ev x).toLinearMap))).2
    (fun y t => Submodule.subset_span ⟨y, t, rfl⟩) (e.ge (Submodule.subset_span r))
end
theorem aux_sym_1704 : auxDef_11956 := fun T m m' => ⟨fun g => of_prime_lem_133 (aux_lem_9917 (aux_lem_24251 m m' g) (aux_lem_24251 m' m g⁻¹)) fun _ _ _ _ ⟨a, b⟩ =>
  aux_lem_32542 a.1 (by simpa using b.1) a.2 b.2, fun x r => by
  obtain ⟨c, k, n⟩ := ((m.aux_sym_8060 _).1 ⟨x, rfl⟩).1
  exact of_prime_lem_133 (of_complex_lem_823 fun i => aux_lem_9917 (aux_mem_lem_463 (aux_lem_29301 r (m.z i))) (aux_mem_lem_463 (aux_lem_29301 r (m.z i)).inv)) fun _ V _ _ h =>
    aux_iff_lem_218.2 ⟨fun i => (h i).1, c, k, fun i q => (aux_iff_lem_1376 V (h i).1).2 fun z => ((aux_sym_236 V).1 z).elim (n i q) fun z => z (h i).2⟩⟩

theorem aux_sym_4440 (p1 : aux_sym_9078.F.aux_sym_918) (aux_sym_6713 : aux_sym_9078.F.mvpolyIdealComplexDef_41) (ib : mvpolyPolyIdealDef_3) : auxDef_9806 := by
  intro T m ι _ _ j f u C aux_sym_3336 f1 u1 hC
  classical
  let r : m.κ ⊕ Option ι → T.R := Sum.elim m.z fun o => o.elim f u
  obtain ⟨A, l, fx⟩ := m.aux_lem_22754 r
  have aux_sym_10896 : ∀ x P, eval (fun a => T.ev x (r a)) (map (algebraMap aux_sym_4014 ℂ) P) = T.ev x (aeval r P) := fun x P => by
    rw [eval_map, ← aeval_def, comp_aeval_apply]
  haveI := RingHom.ker_isPrime (aeval (R := aux_sym_4014) r)
  obtain ⟨P₀, a0, aux_sym_3389⟩ := (Ideal.comap_map_eq_self_iff_of_isPrime (f := map (algebraMap aux_sym_4014 ℂ)) (RingHom.ker (aeval (R := aux_sym_4014) r))).1
    (le_antisymm (fun Q q => aux_lem_25856 fun x => (aux_sym_10896 x Q).symm.trans ((Ideal.map_le_iff_le_comap (K := RingHom.ker
      (eval fun a => T.ev x (r a)))).2 (fun R z => (aux_sym_10896 x R).trans (by rw [show aeval r R = 0 from z, map_zero])) q)) Ideal.le_comap_map)
  obtain ⟨η, h_step_17050, h_step_25330⟩ := aux_sym_6713 _ P₀ aux_sym_9078.F.aux_sym_4014 a0 ((Algebraic.countable ℚ ℂ).mono fun x a => mem_algebraicClosure_iff.1 a)
  have pt : ∀ x, (fun a => T.ev x (r a)) ∈ zeroLocus ℂ (aux_sym_9078.F.mvpolyIdealComplexDef_8 aux_sym_9078.F.aux_sym_4014 η) := fun x =>
    (Ideal.span_le (I := RingHom.ker (eval _))).2 fun Q ⟨q, e⟩ => by
      obtain ⟨R, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap aux_sym_4014 ℂ)).2 fun a k =>
        let ⟨d, _, k⟩ := mem_coeffs_iff.1 k; ⟨⟨_, q d⟩, k.symm⟩
      exact (aux_sym_10896 x R).trans (by rw [show aeval r R = 0 from aux_sym_3389.le (h_step_25330 _ q e), map_zero])
  obtain ⟨x₀⟩ : Nonempty T.X := by_contra fun n => one_ne_zero (aux_lem_25856 (f := 1) fun x => (n ⟨x⟩).elim)
  obtain ⟨c, k, n⟩ := ((m.aux_sym_8060 _).1 ⟨x₀, rfl⟩).1
  replace n := (m.aux_lem_6059 (T.ev x₀ : T.R →+* ℂ)).2 n
  let b : MvPolynomial (m.κ ⊕ Option ι) ℂ := ∏ i ∈ c.support, X (.inl i) ^ c i
  have aux_sym_8738 : ∀ x, eval (fun a => T.ev x (r a)) b = T.ev x (m.aux_sym_176 c) := fun x => by simp [b, r, aux_sym_6412.aux_sym_176, Finsupp.prod]
  obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := ib _ (aux_sym_9078.F.mvpolyIdealComplexDef_8 aux_sym_9078.F.aux_sym_4014 η) (X (.inr none) * b) b (Set.range fun i => .inr (some i))
    ((p1 _ _ η).1 (inferInstanceAs (IsAlgClosed aux_sym_4014))) (fun z => n ((aux_sym_8738 x₀).symm.trans (pt x₀ b z))) fun B => ⟨|C| * |B|, fun y aux_sym_2778 y2 h_step_28263 => by
      obtain ⟨x, e⟩ := m.aux_sym_9066 (aeval r) (aeval y) l.op (fun P => (Algebra.adjoin_le (S := aux_sym_4831 A) (Set.range_subset_iff.2 fx))
        ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨P, rfl⟩)) (fun P z => (aeval_map_algebraMap ℂ y P).symm.trans (aux_sym_2778 _
          (Ideal.subset_span ⟨fun d => by rw [coeff_map]; exact Subtype.property _, h_step_17050 _ (aux_sym_3389.ge z)⟩))) (fun i => X (.inl i))
        (fun i => aeval_X _ _) ⟨c, k, fun i q z => y2 (by
          rw [map_prod]
          exact Finset.prod_eq_zero q (by simp [show y (.inl i) = 0 by simpa using z, Finsupp.mem_support_iff.1 q]))⟩
      replace e : ∀ a, y a = T.ev x (r a) := fun a => by simpa using e (X a)
      rw [map_mul, mul_div_cancel_right₀ _ y2, eval_X, e]
      exact (hC x).trans (mul_le_mul (le_abs_self C) ((pi_norm_le_iff_of_nonneg (abs_nonneg B)).2 fun i =>
        ((congrArg _ (e _)).symm.trans_le (h_step_28263 _ ⟨i, rfl⟩)).trans (le_abs_self B)) (norm_nonneg _) (abs_nonneg C))⟩
  let S := {y | ∃ a ∈ Submonoid.closure (Set.range u), ∃ i < Q.natDegree, y = m.aux_sym_176 c * (a * f ^ i)}
  have s1 : ∀ i < Q.natDegree, ∀ q : MvPolynomial (Set.range fun i => (.inr (some i) : m.κ ⊕ Option ι)) ℂ,
      ∀ a ∈ Submonoid.closure (Set.range u), (fun x => eval (fun j => T.ev x (r j.1)) q * T.ev x (m.aux_sym_176 c * (a * f ^ i))) ∈
        Submodule.span ℂ ((fun f x => T.ev x f) '' S) := fun i l q => by
    induction q using MvPolynomial.induction_on with
    | C d =>
      intro a t
      simp only [eval_C]; exact Submodule.smul_mem _ d (Submodule.subset_span (Set.mem_image_of_mem _ ⟨a, t, i, l, rfl⟩))
    | add a b v w => exact fun a t => by simp only [map_add, add_mul]; exact add_mem (v a t) (w a t)
    | mul_X q e v =>
      obtain ⟨_, e, rfl⟩ := e
      intro a t
      convert v _ (mul_mem t (Submonoid.subset_closure ⟨e, rfl⟩)) using 2 with x
      simp [r]; ring
  have s2 : m.aux_sym_176 c * f ^ Q.natDegree ∈ Submodule.span aux_sym_4014 S := submodule_mem_of_complex_lem (by
    convert neg_mem (sum_mem fun i t => s1 i (Finset.mem_range.1 t) (Q.coeff i) 1 (one_mem _)) using 2 with x
    by_cases z : T.ev x (m.aux_sym_176 c) = 0
    · simp [z]
    have := aux_sym_1492 _ (pt x) (aux_sym_8738 x ▸ z)
    rw [map_mul, mul_div_cancel_right₀ _ (aux_sym_8738 x ▸ z), eval_X, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, aux_sym_1323.coeff_natDegree,
      map_one, one_mul, add_eq_zero_iff_eq_neg'] at this
    rw [map_mul, map_pow, show T.ev x f ^ _ = _ from this]
    simp [Finset.mul_sum, mul_left_comm, r])
  have aux_sym_7098 : ∀ y ∈ Submodule.span aux_sym_4014 S, ∃ y', y = m.aux_sym_176 c * y' ∧ aux_sym_3372 fun _ V => ∀ x, (∀ i, T.ev x (u i) ∈ V) → 1 < V.valuation (T.ev x f) →
      V.valuation (T.ev x y') < V.valuation (T.ev x f) ^ Q.natDegree := fun y t => by
    induction t using Submodule.span_induction with
    | mem y t =>
      obtain ⟨a, t, i, l, rfl⟩ := t
      refine ⟨_, rfl, aux_lem_20271 fun _ V x v w => ?_⟩
      rw [map_mul, map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 ((Submonoid.closure_le (S := V.toSubring.toSubmonoid.comap (T.ev x))).2
        (Set.range_subset_iff.2 v) t))).trans_lt (pow_lt_pow_right₀ w l)
    | zero => exact ⟨0, by simp, aux_lem_20271 fun _ V x _ w => by simpa using pow_pos (zero_lt_one.trans w) _⟩
    | add _ _ _ _ v w =>
      obtain ⟨a, rfl, v⟩ := v
      obtain ⟨b, rfl, w⟩ := w
      exact ⟨a + b, by ring, of_prime_lem_133 (aux_lem_9917 v w) fun _ V _ _ k x s t => by
        rw [map_add]; exact Valuation.map_add_lt _ (k.1 x s t) (k.2 x s t)⟩
    | smul d _ _ v =>
      obtain ⟨a, rfl, v⟩ := v
      exact ⟨d • a, (mul_smul_comm _ _ _).symm, of_prime_lem_133 (aux_lem_9917 v (aux_mem_lem_463 (mem_algebraicClosure_iff.1 d.2))) fun _ V _ _ k x s t => by
        rw [map_smul, Algebra.smul_def, map_mul]
        exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 k.2)).trans_lt (k.1 x s t)⟩
  obtain ⟨y, e, aux_sym_9858⟩ := aux_sym_7098 _ s2
  obtain rfl := mul_left_cancel₀ (fun z => n (by simp [z])) e
  refine of_prime_lem_133 aux_sym_9858 fun _ V _ _ h x => ?_
  obtain ⟨i, -, aux_sym_4537⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (T.ev x (u i))) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  by_cases z : T.ev x (u i) = 0
  · have : (fun i => T.ev x (u i)) = 0 := funext fun a => by simpa [z] using aux_sym_4537 a (Finset.mem_univ a)
    simp [show T.ev x f = 0 by simpa [this] using hC x]
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (T.ev x (u i))⁻¹ aux_sym_3336
  have t0 : t ≠ 0 := fun e => inv_ne_zero z (by rw [← ht, e, zero_pow aux_sym_3336.ne'])
  have sc : ∀ a, T.aux_sym_235 j a → (V.valuation (T.ev (Units.mk0 t t0 • x) a) ≤ 1 ↔ V.valuation (T.ev x a) ≤ V.valuation (T.ev x (u i))) :=
    fun a d => by
      rw [show T.ev _ a = _ from d _ x, Units.val_mk0, ht, map_mul, map_inv₀, inv_mul_le_one₀ (by simpa [zero_lt_iff] using z)]
  exact (sc f f1).1 (not_lt.1 fun w => (h _ (fun a => (V.valuation_le_one_iff _).1 ((sc _ (u1 a)).2 (aux_sym_4537 a (Finset.mem_univ a)))) w).ne
    (by rw [map_pow, map_pow]))

end aux_sym_6671.aux_sym_7922
