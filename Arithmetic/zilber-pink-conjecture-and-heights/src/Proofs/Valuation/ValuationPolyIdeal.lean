import Proofs.Valuation.ValuationRingHomAlgHomEqZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_9823
open MvPowerSeries IsLocalRing aux_sym_6671.aux_sym_4702 aux_sym_6671.AuxNs64 aux_sym_6671.AuxNs64.P aux_sym_6671.aux_sym_3000
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {p j : ℕ} {e f : T.R} {w : ValuationSubring T.Ω} {A : Subgroup T.G} {g γ : T.G}
  {s : ℂˣ} {Φ : aux_sym_5908 T} {x y : T.X} {I : aux_sym_6119 m} {τ : aux_sym_2678 T}

theorem of_complex_lem_202 {σ : Type} [Finite σ] {E F : MvPowerSeries σ ℂ} (h : aux_sym_4592 V E) (u : V.valuation (constantCoeff E) = 1) (k : aux_sym_4592 V (E * F)) :
    aux_sym_4592 V F := aux_sym_9403 (aux_mem_lem_1675 u (map_mul constantCoeff E F ▸ k 0)) fun G a _ => ⟨E, by
  rw [sub_mul, mul_comm F]; exact aux_lem_3276 (aux_lem_2365 a h) k, u⟩
theorem mem_of_complex_lem_48 {σ σ' : Type} {a : σ → MvPowerSeries σ' ℂ} (s : HasSubst a) (h : ∀ i, a i ∈ aux_sym_6401 V σ') {F : MvPowerSeries σ ℂ}
    (k : aux_sym_4592 V F) : subst a F ∈ aux_sym_6401 V σ' := ⟨(of_complex_lem_908 s fun i => (h i).1).1 k, fun i d => by
  rw [coeff_pderiv, coeff_subst s]
  refine finsum_induction (fun z => V.valuation (z * (d i + 1)) < 1) (by simp)
    (fun _ _ u v => by rw [add_mul]; exact V.valuation.map_add_lt u v) fun n => ?_
  rw [smul_eq_mul, mul_assoc, ← coeff_pderiv]
  exact aux_sym_6681 (k n) ((prod_mem (S := aux_sym_6401 V σ') fun l _ => pow_mem (h l) _).2 i d)⟩
theorem aux_decl_831 {R L : Type} [CommRing R] [Field L] (f : R →+* L) (O : ValuationSubring L) (h : ∀ a, f a ∈ O) :
    ∃ (k : Type) (_ : Field k) (ρ : R →+* k), ∀ a, ρ a = 0 ↔ O.valuation (f a) < 1 :=
  ⟨_, _, (residue O).comp (f.codRestrict O h), fun _ => aux_iff_lem_1633 _⟩
theorem ring_hom_eq_lem_15 {R L : Type} [CommRing R] [Field L] (f : R →+* L) : ∃ (k : Type) (_ : Field k) (r : R →+* k) (i : k →+* L),
    i.comp r = f ∧ ∀ b, ∃ a a', b = r a / r a' :=
  ⟨_, _, f.codRestrict (Subfield.closure (f.range : Set L)) fun a => Subfield.subset_closure (f.mem_range_self a), Subfield.subtype _, rfl,
    fun b => by
      obtain ⟨_, u, _, v, z⟩ := Subfield.mem_closure_iff.1 b.2
      rw [Subring.closure_eq] at u v
      exact u.imp fun _ u => v.imp fun _ v => Subtype.ext (z.symm.trans (congrArg₂ _ u.symm v.symm))⟩
theorem aux_sym_4949 (G : AuxStruct77 m V p) (h : f ∈ m.B V ⊥) (a : f ∈ T.aux_sym_35 m.Γ) : f ∈ m.A V ⊤ := G.2.elim fun _ ⟨_, _, k⟩ => k.2.aux_decl_130 a (aux_lem_33340.1 h)
theorem aux_lem_11328 (G : AuxStruct77 m V p) (u : m.AuxNs417 V w) (h : ∀ γ ∈ m.Γ, T.ι (T.ρ γ f) ∈ w) : IsIntegral (m.A V ⊤) f := by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨P, a, b, c⟩ := m.aux_decl_124 f
  exact AuxNs462.T.of_poly_subring_lem _ a (fun n => G.aux_sym_208 u (c n).1 ((c n).2 (w.toSubring.comap T.ι) h)) b
theorem aux_lem_18407 {q : aux_sym_2031 m.Γ A} (n : q ≠ (1 : m.Γ)) : (q.out : T.G) ∉ A := fun h =>
  n (q.out_eq.symm.trans (QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using h)))
variable (m V A w e) in
structure AuxNs163 : Prop where
  aux_sym_7356 : m.AuxNs417 V w
  lv : A ∈ T.Op ∧ A ≤ m.Γ
  mem : e ∈ m.B V A
  dg : ∃ k, T.aux_sym_235 k e
  one : w.valuation (T.ι e) = 1
  off : ∀ γ ∈ m.Γ, γ ∉ A → w.valuation (T.ι (T.ρ γ e)) < 1
theorem AuxNs998.aux_decl_321 (d : AuxNs998 m V w A) (u : m.AuxNs417 V w) (o : A ∈ T.Op) (le : A ≤ m.Γ) : ∃ e, AuxNs163 m V e w A := by
  classical
  have := aux_lem_22117 (m := m) le_rfl o
  have := Fintype.ofFinite (aux_sym_2031 m.Γ A)
  choose k θ a b c l using fun q : aux_sym_2031 m.Γ A => show ∃ k, ∃ θ ∈ m.B V A, T.aux_sym_235 k θ ∧ w.valuation (T.ι θ) = 1 ∧
      ((q.out : T.G) ∉ A → w.valuation (T.ι (T.ρ q.out θ)) < 1) from by_contra fun n => n ⟨0, 1, one_mem _, by simpa using alg_hom_lem_50 1, by simp,
    fun z => (z (d _ q.out.2 fun j f a b c => aux_sym_9905 (aux_sym_7921 u a) fun t => n ⟨j, f, a, b, t, fun _ => c⟩)).elim⟩
  refine ⟨∏ q, θ q, u, ⟨o, le⟩, prod_mem fun q _ => a q, ⟨_, prod_mem_of_finset_lem_25 _ fun q _ => b q⟩, by simp [c], fun γ r n => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ((⟨γ, r⟩ : m.Γ) : aux_sym_2031 m.Γ A)), map_mul, map_mul]
  refine small (aux_eq_lem_10968 (m.aux_sym_7997.1 (a _)).1 (⟨γ, r⟩ : m.Γ) ▸ l _ fun z => n ?_) (aux_sym_7921 u (aux_sym_7891 r (prod_mem fun q _ => a q)))
  obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) ⟨γ, r⟩
  exact (A.mul_mem_cancel_right (x := t.1.1) t.2).1 (by simpa [e] using z)
namespace AuxNs163
variable (S : AuxNs163 m V e w A) (G : AuxStruct77 m V p)
include S G
theorem aux_sym_9569 (aux_sym_8261 : aux_sym_2654) (a : f ∈ T.aux_sym_35 A) (h : T.ι f ∈ w) : ∃ N : ℕ, e ^ N * f ∈ m.B V A := by
  obtain ⟨N, k⟩ := ((aux_sym_8261 T m V p G).2.1 e).2.2 (m.aux_sym_7997.1 S.mem).2
  obtain ⟨n, r⟩ := ((aux_sym_8261 T m V p G).2.1 f).1
  have b : e ^ (N * n) * f ∈ T.aux_sym_35 A := (aux_sym_4831 A).mul_mem ((aux_sym_4831 A).pow_mem (m.aux_sym_7997.1 S.mem).1 _) a
  refine ⟨N * n, m.aux_sym_7997.2 ⟨b, aux_lem_11328 G S.aux_sym_7356 fun γ l => ?_⟩⟩
  by_cases c : γ ∈ A
  · rw [b γ c, map_mul, map_pow]; exact mul_mem (pow_mem (aux_mem_lem_317 S.one) _) h
  have : (p : T.Ω) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  refine aux_iff_lem_1353.1 ?_
  convert mul_mem (pow_mem (aux_sym_3308 ((map_pow (aux_sym_6869 (T.ρ γ) w).valuation (T.ι e) N).trans_le (k _ (aux_lem_16829 S.aux_sym_7356 l) (aux_iff_lem_1143.2 (S.off γ l c))))) n) ((aux_lem_16829 S.aux_sym_7356 l).int r) using 1
  simp only [map_mul, map_pow, map_natCast, div_pow, pow_mul]; field_simp
theorem aux_sym_283 (k : m.aux_sym_3628 V y) (u : V.valuation (T.ev y e) = 1) (l : γ ∈ m.Γ) (n : γ ∉ A) : V.valuation (T.ev y (T.ρ γ e)) < 1 := by
  rw [← aux_eq_lem_12579 u, ← map_mul]
  refine aux_sym_209 G S.aux_sym_7356 (mul_mem (aux_sym_9577 S.mem) (aux_sym_7891 l S.mem)) (fun a b => ?_) k
  rw [map_mul, map_mul, ← aux_eq_lem_12397]
  by_cases c : a ∈ A
  exacts [aux_sym_6681 (aux_sym_7921 S.aux_sym_7356 (aux_sym_7891 b S.mem)) (S.off _ (mul_mem b l) fun z => n ((A.mul_mem_cancel_left c).1 z)),
    small (S.off a b c) (aux_sym_7921 S.aux_sym_7356 (aux_sym_7891 (mul_mem b l) S.mem))]
theorem aux_sym_6690 (aux_sym_8261 : aux_sym_2654) (aux_sym_9412 : auxDef_3965) (c : auxDef_1495 m V y I τ) (u : V.valuation (T.ev y e) = 1) (a : f ∈ T.aux_sym_35 A) (h : T.ι f ∈ w) :
    aux_sym_4592 V (τ f) ∧ (w.valuation (T.ι f) < 1 → aux_sym_10453 V (τ f)) := by
  classical
  have := aux_lem_22117 (m := m) le_rfl S.lv.1
  have := Fintype.ofFinite (aux_sym_2031 m.Γ A)
  have t := c.2.2.1
  have h1 : ∀ f ∈ m.B V A, V.valuation (T.ev y f) = 1 → aux_sym_4592 V (τ (e * f)) := fun f a v => by
    have b := neg_mem (mul_mem S.mem a)
    have v : V.valuation (T.ev y (e * f)) = 1 := by simp [u, v]
    refine aux_sym_9403 (t _ ▸ aux_mem_lem_317 v) fun F k l => ⟨∏ q ∈ Finset.univ.erase ((1 : m.Γ) : aux_sym_2031 m.Γ A), (F + τ (T.ρ q.out (-(e * f)))), ?_, ?_⟩
    · rw [sub_eq_add_neg, ← map_neg, ← aux_lem_23791 (H := m.Γ) (m.aux_sym_7997.1 b).1, aux_lem_23791 (H := m.Γ) (m.aux_sym_7997.1 b).1]
      have := Polynomial.eval₂_finset_prod (τ : T.R →+* AuxNs30 T ℂ) Finset.univ
        (fun q : aux_sym_2031 m.Γ A => Polynomial.X + Polynomial.C (T.ρ q.out (-(e * f)))) F
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C, RingHom.coe_coe] at this
      rw [← Finset.mul_prod_erase _ (fun q : aux_sym_2031 m.Γ A => F + τ _) (Finset.mem_univ ((1 : m.Γ) : aux_sym_2031 m.Γ A)), aux_lem_23791 (m.aux_sym_7997.1 b).1] at this
      rw [← this, Polynomial.eval₂_eq_sum_range]
      refine aux_iff_lem_1414.2 (sum_mem fun n _ => mul_mem (aux_iff_lem_1414.1 ((aux_sym_9412 T m V p G y).2 I τ c ⟨_, aux_sym_4949 G ?_ (aux_lem_6610 (m.aux_sym_7997.1 b).1 n)⟩).1)
        (pow_mem (aux_iff_lem_1414.1 k) n))
      rw [show (∏ q : aux_sym_2031 m.Γ A, _) = (∏ q : aux_sym_2031 m.Γ A, (Polynomial.X + Polynomial.C (⟨_, aux_sym_7891 q.out.2 b⟩ : m.B V ⊥))).map (m.B V ⊥).subtype by
        simp [Polynomial.map_prod], Polynomial.coeff_map]
      exact Subtype.property _
    · rw [map_prod, map_prod]
      refine Finset.prod_eq_one fun q n => aux_sym_3679 v ?_
      rw [map_add, l, t, t, add_sub_cancel_left, map_neg, map_neg, Valuation.map_neg, map_mul, map_mul]
      exact small (S.aux_sym_283 G c.1 u q.out.2 (aux_lem_18407 (Finset.ne_of_mem_erase n))) (aux_sym_6412.aux_mem_lem_769 c.1.1 (aux_sym_7891 q.out.2 a))
  have h0 : aux_sym_4592 V (τ e) := mul_one e ▸ h1 1 (one_mem _) (by simp)
  have h2 : ∀ (N : ℕ) f, aux_sym_4592 V (τ (e ^ N * f)) → aux_sym_4592 V (τ f) := fun N f k => of_complex_lem_202 (E := τ e ^ N) (aux_iff_lem_1414.2 (pow_mem (aux_iff_lem_1414.1 h0) N))
    (by simp [t, u]) (by simpa using k)
  have h3 : ∀ f ∈ T.aux_sym_35 A, T.ι f ∈ w → aux_sym_4592 V (τ f) := fun f a h => by
    obtain ⟨N, k⟩ := S.aux_sym_9569 G aux_sym_8261 a h
    refine h2 N f (h2 1 _ ?_)
    rw [pow_one]
    by_cases v : V.valuation (T.ev y (e ^ N * f)) = 1
    · exact h1 _ k v
    · have := aux_lem_3276 (h1 _ (add_mem k (one_mem _)) (aux_sym_3679 (a := 1) (map_one _) (by
        rw [map_add, map_one, add_sub_cancel_right]; exact aux_sym_9905 (aux_sym_6412.aux_mem_lem_769 c.1.1 k) v))) h0
      rwa [← map_sub, mul_add, mul_one, add_sub_cancel_right] at this
  refine ⟨h3 f a h, fun l => ?_⟩
  obtain ⟨b, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := alg_hom_complex_lt_lem G S.aux_sym_7356 l
  rw [aux_sym_5404, map_mul, AlgHom.commutes]
  exact aux_lem_2140 (complex_lem_231 aux_sym_8407) (h3 _ ((aux_sym_4831 A).mul_mem ((aux_sym_4831 A).algebraMap_mem _) a) aux_sym_6691)
theorem aux_sym_79 (a : f ∈ m.B V A) : ∃ b ∈ m.A V ⊤, w.valuation (T.ι b - T.ι (e * f)) < 1 := by
  classical
  have := aux_lem_22117 (m := m) le_rfl S.lv.1
  have := Fintype.ofFinite (aux_sym_2031 m.Γ A)
  have b := mul_mem S.mem a
  refine ⟨_, aux_sym_4949 G (sum_mem fun q _ => aux_sym_7891 q.out.2 b) (aux_lem_19745 (m.aux_sym_7997.1 b).1), ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((1 : m.Γ) : aux_sym_2031 m.Γ A)), aux_lem_23791 (m.aux_sym_7997.1 b).1, map_add, add_sub_cancel_left, map_sum]
  refine w.valuation.map_sum_lt one_ne_zero fun q n => ?_
  rw [map_mul, map_mul]
  exact small (S.off _ q.out.2 (aux_lem_18407 (Finset.ne_of_mem_erase n))) (aux_sym_7921 S.aux_sym_7356 (aux_sym_7891 q.out.2 a))
theorem aux_sym_5256 (aux_sym_10648 : AuxNs6120) (c : auxDef_1495 m V x I τ) (a : f ∈ m.B V A) (d : T.aux_sym_235 j f) : ∃ k, ∃ h ∈ m.A V ⊤, ∃ b ∈ m.A V ⊤, T.aux_sym_235 k h ∧
    V.valuation (T.ev x b) = 1 ∧ w.valuation (T.ι (b * f - h)) < 1 := by
  obtain ⟨L, _, ρ, h_step_16186⟩ := aux_decl_831 (T.ι.comp (m.B V A).subtype) w fun a => aux_sym_7921 S.aux_sym_7356 a.2
  have aux_sym_9724 : ∀ a b, ρ a = ρ b ↔ w.valuation (T.ι a.1 - T.ι b.1) < 1 := fun a b => by
    rw [← sub_eq_zero, ← map_sub, h_step_16186, map_sub]; rfl
  obtain ⟨κ, _, r, i, e1, e2⟩ := ring_hom_eq_lem_15 (ρ.comp (Subring.inclusion (m.aux_le_lem_1756 S.lv.2)))
  have aux_sym_7858 : ∀ a, i (r a) = ρ ⟨a.1, m.aux_le_lem_1756 S.lv.2 a.2⟩ := RingHom.congr_fun e1
  have R : aux_sym_6687 r := ⟨fun a => by rw [← map_eq_zero i, aux_sym_7858, h_step_16186]; exact (S.aux_sym_7356 a).2, e2⟩
  obtain ⟨u, u1, aux_sym_8753⟩ := S.aux_sym_79 G a
  obtain ⟨v, v1, v2⟩ := S.aux_sym_79 G (one_mem _)
  have z : i (r ⟨u, u1⟩ / r ⟨v, v1⟩) = ρ ⟨f, a⟩ := by
    rw [map_div₀, aux_sym_7858, aux_sym_7858, (aux_sym_9724 ⟨v, _⟩ (⟨e, S.mem⟩ * 1)).2 v2, (aux_sym_9724 ⟨u, _⟩ (⟨e, S.mem⟩ * ⟨f, a⟩)).2 aux_sym_8753, mul_one, map_mul,
      mul_div_cancel_left₀ _ fun z => ((h_step_16186 ⟨e, S.mem⟩).1 z).ne S.one]
  obtain ⟨l, l1, aux_sym_1247⟩ := c.2.1
  obtain ⟨N, h, k⟩ := aux_sym_10648 T m m V p _ _ r r G G R R l l1 I ⟨_, aux_mem_lem_1971 G l I⟩ rfl (r ⟨u, u1⟩ / r ⟨v, v1⟩) fun O o _ _ => by
    letI := r.toAlgebra
    obtain ⟨P, aux_sym_918, aux_sym_3199⟩ := (m.aux_sym_7997.1 a).2
    refine AuxNs462.T.mem_of_alg_hom_lem_6 (R := m.A V ⊤) ⟨P, aux_sym_918, (map_eq_zero i).1 ((Polynomial.hom_eval₂ P r i _).trans ?_)⟩ O o
    rw [z, e1, ← Polynomial.hom_eval₂, h_step_16186, RingHom.comp_apply, Polynomial.hom_eval₂]
    exact (congrArg (fun y => w.valuation (T.ι y)) aux_sym_3199).trans_lt (by simp)
  have b := pow_mem (aux_mem_lem_1971 G l I) (N + 1)
  obtain ⟨n, t⟩ := eq_of_ring_hom_lem_269 (T.ev x : T.R →+* ℂ) (fun n => m.aux_mem_lem_930 c.1.1 _ (m.coeff_mem_lem_2 b n)) (by simp [aux_sym_1247])
  refine ⟨_, _, m.coeff_mem_lem_2 h.2 (n + j), _, m.coeff_mem_lem_2 b n, coeff_lem_24 _ _, t, ?_⟩
  have := grw S.aux_sym_7356 (sub_mem (mul_mem (m.aux_le_lem_1756 S.lv.2 b) a) (m.aux_le_lem_1756 S.lv.2 h.2)) (by
    rw [map_sub]
    exact (aux_sym_9724 (⟨_, m.aux_le_lem_1756 S.lv.2 (aux_mem_lem_1971 G l I)⟩ ^ (N + 1) * ⟨f, a⟩) ⟨_, m.aux_le_lem_1756 S.lv.2 h.2⟩).1 (by
      rw [map_mul, map_pow, ← z, ← aux_sym_7858 h, ← k, map_mul, map_pow, aux_sym_7858])) (n + j)
  rwa [co, map_sub T.aux_sym_9676, Polynomial.coeff_sub, show (T.aux_sym_9676 _).coeff _ = _ from aux_lem_15502 d _ n] at this
end AuxNs163
theorem aux_eq_lem_5564 (h : m.aux_sym_3628 V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := let ⟨_, k, e⟩ := (aux_sym_6412.aux_iff_lem_218.1 h).2; (aux_sym_6412.aux_decl_429 k).imp e
theorem aux_eq_lem_14904 {L : Type} [Field L] {O : ValuationSubring L} {a b a' b' : L} (p0 : p ≠ 0) (h : O.valuation (a * b ^ p - a' * b' ^ p) < 1)
    (u : a ∈ O) (v : b ∈ O) (u' : O.valuation a' = 1) (v' : O.valuation b' = 1) : O.valuation a = 1 ∧ O.valuation b = 1 :=
  (aux_lem_9223 u (pow_mem v p) (aux_sym_3679 (by simp [u', v']) h)).imp_right fun z => aux_decl_215 v fun n => ((map_pow O.valuation b p).trans_lt (pow_lt_one₀ zero_le n p0)).ne z
theorem aux_sym_734 (G : AuxStruct77 m V p) (b : aux_sym_5800 s g Φ) (Y : Set T.X) (h : ∀ y ∈ Y, m.aux_sym_3628 V y ∧ m.aux_sym_3628 V (s • g • y) ∧
    ∀ i l : m.κ, V.valuation (T.ev y (aux_decl_314 p Φ i l)) < 1) (d : ∀ a : m.A V ⊤, (∀ y ∈ Y, V.valuation (T.ev y a.1) < 1) → a ∈ m.aux_sym_251 V ⊤) :
    ∃ w, aux_sym_2950 m V p Φ w ∧ ∀ f ∈ m.B V ⊥, w.valuation (T.ι f) = 1 → ∃ y ∈ Y, V.valuation (T.ev y f) = 1 := by
  let C : Subring T.R := ⨅ y : Y, V.toSubring.comap (T.ev y.1 : T.R →+* ℂ)
  have c : ∀ {f}, f ∈ C ↔ ∀ y ∈ Y, T.ev y f ∈ V := Subring.mem_iInf.trans Subtype.forall
  let J : Ideal C :=
    { carrier := {f | ∀ y ∈ Y, V.valuation (T.ev y f.1) < 1}
      zero_mem' := fun y _ => by simp
      add_mem' := fun a b y k => by simpa using V.valuation.map_add_lt (a y k) (b y k)
      smul_mem' := fun a _ r y k => by simpa using aux_sym_6681 (c.1 a.2 y k) (r y k) }
  have ⟨_, _, _, _, K⟩ := G.2
  have v := fun (a : m.A V ⊤) y k => m.aux_mem_lem_930 (h y k).1.1 a.1 a.2
  let S : Submonoid C :=
    { carrier := {f | ∃ a ∉ m.aux_sym_251 V ⊤, ∀ y ∈ Y, V.valuation (T.ev y a.1) = 1 → V.valuation (T.ev y f.1) = 1}
      one_mem' := ⟨1, (Ideal.ne_top_iff_one _).1 K.aux_sym_9431.ne_top, fun _ _ => id⟩
      mul_mem' := fun ⟨a, a1, a2⟩ ⟨b, aux_sym_8407, aux_sym_6691⟩ => ⟨a * b, K.aux_sym_9431.mul_notMem a1 aux_sym_8407, fun y k u => by
        have := aux_lem_9223 (v a y k) (v b y k) (map_mul (T.ev y) _ _ ▸ u)
        simp [a2 y k this.1, aux_sym_6691 y k this.2]⟩ }
  obtain ⟨q, _, aux_sym_1323, aux_sym_1492⟩ := J.exists_le_prime_disjoint S (Set.disjoint_left.2 fun f k ⟨a, a1, a2⟩ =>
    a1 (d a fun y l => aux_sym_9905 (v a y l) fun z => (k y l).ne (a2 y l z)))
  obtain ⟨w, k⟩ := AuxNs462.T.aux_sym_195 (f := T.ι.comp C.subtype) (aux_injective_lem_259.comp Subtype.val_injective) q
  have u : m.AuxNs417 V w := fun a => (k ⟨a, c.2 (v a)⟩).imp_right fun e => e.trans ⟨fun z => by_contra fun n =>
    Set.disjoint_left.1 aux_sym_1492 z ⟨a, n, fun _ _ => id⟩, fun z => aux_sym_1323 fun y l => aux_sym_6412.aux_lem_33271 (h y l).1.1 z⟩
  have φ : ∀ i, Φ (m.z i) ∈ C := fun i => c.2 fun y l => (b y _).symm ▸ (h y l).2.1.1 i
  obtain ⟨i, z⟩ := aux_eq_lem_9173 G u
  refine ⟨w, ⟨u, fun i => (k ⟨_, φ i⟩).1, ⟨i, aux_decl_215 (k ⟨_, φ i⟩).1 fun n => Set.disjoint_left.1 aux_sym_1492 ((k ⟨_, φ i⟩).2.1 n)
    ⟨aux_sym_5491 m V i, fun t => ((u _).2.2 t).ne z, fun y l t => ?_⟩⟩, fun i l => (k ⟨_, c.2 fun y t => aux_sym_5023 ((h y t).2.2 i l)⟩).2.2
      (aux_sym_1323 fun y t => (h y t).2.2 i l)⟩, fun f a t => by_contra fun n => ((k ⟨f, c.2 fun y l => aux_sym_6412.aux_mem_lem_769 (h y l).1.1 a⟩).2.2
        (aux_sym_1323 fun y l => aux_sym_9905 (aux_sym_6412.aux_mem_lem_769 (h y l).1.1 a) fun z => n ⟨y, l, z⟩)).ne t⟩
  obtain ⟨n, o⟩ := aux_eq_lem_5564 (h y l).2.1
  have := (h y l).2.2 i n
  simp only [map_sub, map_mul (T.ev y), map_pow (T.ev y)] at this
  exact (aux_eq_lem_14904 G.1.ne_zero this (c.1 (φ i) y l) ((h y l).1.1 n) ((b y _).symm ▸ o) t).1
theorem aux_lem_26112 (G : AuxStruct77 m V p) (i : m.AuxNs199 V m g) (u : m.AuxNs417 V w) : m.AuxNs417 V (aux_sym_6869 (T.ρ g) w) := fun a => by
  have ⟨_, _, _, _, K⟩ := G.2
  have b : ∀ a : m.A V ⊤, T.ι a.1 ∈ aux_sym_6869 (T.ρ g) w := fun a => aux_iff_lem_1353.2 (aux_sym_7921 u ((i.1 _).2 (m.aux_le_lem_1756 bot_le a.2)))
  refine ⟨b a, fun l => by_contra fun n => ?_, fun l => ?_⟩
  · obtain ⟨c, c1, c2, aux_sym_10146⟩ := alg_hom_complex_lt_lem G u (aux_iff_lem_1143.1 l)
    obtain ⟨e, e1, e2, aux_sym_7858⟩ := aux_lem_1556 G bot_le u aux_mem_lem_896 c2
    have c0 : c ≠ 0 := fun z => n (by rw [show a = 0 from Subtype.ext ((T.ρ g).injective (by simpa [z] using aux_sym_10146))]; exact zero_mem _)
    have := aux_sym_7921 u ((i.1 _).2 (aux_lem_33340.2 (K.aux_sym_8261 (f := T.ρ g⁻¹ (algebraMap aux_sym_4014 T.R c⁻¹ * e)) fun v t => aux_mem_lem_1675 (t.aux_sym_303 n)
      (map_mul T.ι _ _ ▸ aux_sym_7921 t ((i.1 _).1 (by rw [map_mul, aux_eq_lem_28]; convert aux_sym_7858 using 1; ring))))))
    have := small ((u.alg_hom_complex_iff_lem_2 c).2 c1) this
    rw [aux_eq_lem_28, ← map_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ c0, map_one, one_mul] at this
    exact this.ne e2
  · obtain ⟨q, -, k⟩ := AuxNs462.T.aux_decl_415 (T.ι.comp (m.A V ⊤).subtype) _ b
    refine (k a).1 ((Ideal.span_le.2 ?_ : m.aux_sym_251 V ⊤ ≤ q) l)
    rintro a ⟨c, l, r⟩
    exact (k a).2 (aux_iff_lem_1143.2 (by rw [show (m.A V ⊤).subtype a = _ from r, AlgEquiv.commutes]; exact (u.alg_hom_complex_iff_lem_2 c).2 l))
theorem aux_lem_2589 (a : f ∈ T.aux_sym_35 A) (l : γ ∈ A) (x : T.X) : T.ev (γ • x) f = T.ev x f := (congrArg _ (a γ l).symm).trans (T.aux_sym_2867 γ f x)
theorem aux_sym_5875 (G : AuxStruct77 m V p) (c : auxDef_1495 m V x I τ) (l : γ ∈ m.Γ) : auxDef_1495 m V (γ • x) I (τ.comp (T.ρ γ⁻¹)) :=
  ⟨c.1.smul l, c.2.1.imp fun a k => ⟨k.1, (aux_lem_2589 (m.aux_mem_lem_2490 (aux_mem_lem_1971 G a I)) l x).symm ▸ k.2⟩,
    fun f => (c.2.2.1 _).trans (by simpa using aux_eq_lem_303 γ⁻¹ x f), fun b =>
      (congrArg τ (m.aux_sym_961 _ _ (inv_mem l))).trans ((aux_lem_2589 (m.aux_sym_961 (I b)) l x).symm ▸ c.2.2.2 b)⟩

end aux_sym_6671.aux_sym_9823
