import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly60

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_3096
open Polynomial

variable {L : Type} [Field L] [CharZero L] {n : ℕ} {T : Fin (n + 1) → L} {O : ValuationSubring L}

theorem aux_eq_lem_8125 {V : ValuationSubring L} {w : L} (h0 : w ≠ 0) (h : w ∈ V) (h' : w⁻¹ ∈ V) : V.valuation w = 1 :=
  ((V.valuation_le_one_iff _).2 h).eq_or_lt.resolve_right fun l =>
    (V.mem_nonunits_iff_or.1 (V.mem_nonunits_iff.2 l)).elim h0 fun e => e h'

theorem le_of_mvpoly_lem_130 {σ : Type} {x : σ → L} {V : ValuationSubring L} {γ : V.ValueGroup} (hγ : 1 ≤ γ)
    (h : ∀ i, V.valuation (x i) ≤ γ) {J : MvPolynomial σ ℤ} {C : ℕ} (aux_sym_5952 : J.totalDegree ≤ C) :
    V.valuation (aux_sym_1037 x J) ≤ γ ^ C := by
  conv_lhs => rw [J.as_sum, map_sum]
  refine V.valuation.map_sum_le fun μ hμ => ?_
  rw [aeval_eq_of_mvpoly_lem_140, MvPolynomial.aeval_monomial, map_mul, Finsupp.prod, map_prod]
  refine (mul_le_of_le_one_left' (le_of_valuation_lem_254 _ _)).trans ((Finset.prod_le_prod' (g := fun i => γ ^ μ i) fun i _ => by
    rw [map_pow]; exact pow_le_pow_left' (h i) _).trans ?_)
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ hγ ((MvPolynomial.le_totalDegree hμ).trans aux_sym_5952)

def AuxNs1597 (T : Fin (n + 1) → L) (w a : L) : Prop :=
  ∀ V : ValuationSubring L, (∀ i, T i ∈ V) → (∀ q : ℚ, (q : L) ∈ V) → w⁻¹ ∈ V → a ∈ V

variable (δ : Derivation ℤ L L)

theorem mem_of_mvpoly_lem_74 {V : ValuationSubring L} (h1 : ∀ i, T i ∈ V) (h2 : ∀ q : ℚ, (q : L) ∈ V) (h3 : ∀ i, δ (T i) ∈ V)
    (x : MvPolynomial (Fin (n + 1)) ℚ) : δ (aux_sym_5629 T x) ∈ V := by
  induction x using MvPolynomial.induction_on with
  | C a => simp [aux_eq_zero_lem_356]
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, δ.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem (mem_of_mvpoly_lem_2 V h1 h2 p) (by simpa using h3 i)) (mul_mem (mem_of_mvpoly_lem_2 V h1 h2 _) hp)

variable [IsAlgClosed L] [Algebra.IsAlgebraic (AuxNs187 T) L]

theorem AuxNs1597.aux_decl_416 {w a : L} (hw : w ∈ AuxNs187 T) (h : AuxNs1597 T w a) (g : L ≃ₐ[AuxNs187 T] L) : AuxNs1597 T w (g a) := fun V h1 h2 h3 =>
  ValuationSubring.mem_comap.1 (h (V.comap (g : L →+* L)) (fun i => aux_sym_6550 g (aux_sym_2301 T i) (h1 i))
    (fun q => aux_sym_6550 g (SubfieldClass.ratCast_mem _ q) (h2 q)) (aux_sym_6550 g (inv_mem hw) h3))

theorem alg_hom_multiset_iff_lem {K : Type} [Field K] [CharZero K] [Algebra K L] [Algebra.IsAlgebraic K L] (b : L) :
    ∃ s : Multiset L, aeval b (derivative (minpoly K b)) = (s.map (b - ·)).prod ∧
      ∀ x, x ∈ s ↔ x ≠ b ∧ ∃ g : L ≃ₐ[K] L, g b = x := by
  classical
  have := aux_lem_24799 (K := K) (L := L)
  have hi : IsIntegral K b := Algebra.IsIntegral.isIntegral b
  have hm := (minpoly.monic hi).map (algebraMap K L)
  have hr : ∀ x, x ∈ ((minpoly K b).map (algebraMap K L)).roots ↔ ∃ g : L ≃ₐ[K] L, g b = x := fun x => by
    rw [mem_roots hm.ne_zero, IsRoot, eval_map_algebraMap]
    exact ⟨minpoly.exists_algEquiv_of_root' hi.isAlgebraic, by
      rintro ⟨g, rfl⟩; rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  have e := (IsAlgClosed.splits _).eval_root_derivative hm ((hr b).2 ⟨1, rfl⟩)
  rw [derivative_map, eval_map_algebraMap] at e
  exact ⟨_, e, fun x => by
    rw [(nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable K b))).mem_erase_iff, hr]⟩

theorem AuxNs1597.aux_sym_1508 (hT : AlgebraicIndependent ℚ T) (hδ : ∀ i, δ (T i) ∈ aux_decl_700 T) {W : MvPolynomial (Fin (n + 1)) ℚ}
    (hW : W ≠ 0) {aux_sym_2706 : IntermediateField (AuxNs187 T) L} [FiniteDimensional (AuxNs187 T) aux_sym_2706] (hS : AuxNs163 T aux_sym_2706 (aux_sym_5629 T W))
    (a : aux_sym_2706) (ha : AuxNs1597 T (aux_sym_5629 T W) a) : AuxNs1597 T (aux_sym_5629 T W) (δ a) := by
  classical
  intro V h1 h2 h3
  have hF := aux_lem_3772 (y := T) hT fun _ => .inl rfl
  have hw : aux_sym_5629 T W ∈ AuxNs187 T := mem_of_mvpoly_lem_2 _ (aux_sym_2301 T) (SubfieldClass.ratCast_mem _) W
  have u := aux_eq_lem_8125 (hF.aux_sym_82 hW) (mem_of_mvpoly_lem_2 V h1 h2 W) h3
  have aux_sym_8253 := mem_of_mvpoly_lem_74 δ h1 h2 fun i => aux_iff_lem_131.1 (hδ i) V h1
  have aux_sym_7216 : ∀ c : AuxNs187 T, AuxNs1597 T (aux_sym_5629 T W) c → δ c ∈ V := fun c hc => by
    obtain ⟨m, hm⟩ := hF.clear mvpoly_lem_150 (a := (c : L)) hW fun π hπ d => by
      obtain ⟨V', hV⟩ := aux_lem_6812 _ L _ π hF.inj hπ
      refine ⟨V', hV, fun g => hc.aux_decl_416 hw g V' (fun i => by simpa using (hV (MvPolynomial.X i)).1)
        (fun q => by simpa using (hV (MvPolynomial.C q)).1) ?_⟩
      rw [← V'.valuation_le_one_iff, map_inv₀, hV.aux_sym_303 d, inv_one]
    obtain ⟨x, hx⟩ := hF.aux_lem_10440 (b := ⟨_, mul_mem (pow_mem hw m) c.2⟩) hm
    change _ = aux_sym_5629 T W ^ m * (c : L) at hx
    have := sub_mem (aux_sym_8253 x) (mul_mem (hc V h1 h2 h3) (aux_sym_8253 (W ^ m)))
    rw [hx, δ.leibniz, map_pow (aux_sym_5629 T), smul_eq_mul, smul_eq_mul, add_sub_cancel_right] at this
    exact aux_lem_21016 (by rw [map_pow, u, one_pow]) this
  have key : ∀ b : aux_sym_2706, AuxNs1597 T (aux_sym_5629 T W) b → (∀ ι ∈ Finset.univ.erase aux_sym_2706.val, V.valuation (b - ι b) = 1) → δ b ∈ V := by
    intro b hb hs
    obtain ⟨s, e, hs'⟩ := alg_hom_multiset_iff_lem (K := AuxNs187 T) (b : L)
    have u' : V.valuation (aeval (b : L) (derivative (minpoly (AuxNs187 T) (b : L)))) = 1 := by
      rw [e, map_multiset_prod, Multiset.map_map]
      refine Multiset.prod_eq_one fun x hx => ?_
      obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨ne, g, rfl⟩ := (hs' ρ).1 hρ
      exact hs (aux_sym_4713 aux_sym_2706 g) (Finset.mem_erase.2 ⟨fun e => ne (AlgHom.congr_fun e b), Finset.mem_univ _⟩)
    rw [← V.valuation_le_one_iff, aux_eq_lem_11478 (K := AuxNs187 T) δ, map_div₀, u', div_one, Valuation.map_neg]
    exact sum_le_of_poly_coeff_lem _ (fun c => δ (algebraMap (AuxNs187 T) L c)) ((V.valuation_le_one_iff _).2 (hb V h1 h2 h3)) fun i =>
      (V.valuation_le_one_iff _).2 (aux_sym_7216 _ fun V' a1 a2 a3 => aux_lem_381 V'.toSubring (fun g => hb.aux_decl_416 hw g V' a1 a2 a3) i)
  have cl : ∀ (x y : aux_sym_2706) (m : ℕ), AuxNs1597 T (aux_sym_5629 T W) x → AuxNs1597 T (aux_sym_5629 T W) y → AuxNs1597 T (aux_sym_5629 T W) (x - m * y : aux_sym_2706) :=
    fun x y m hx hy V' a1 a2 a3 => by
      simpa using sub_mem (hx V' a1 a2 a3) (mul_mem (natCast_mem V' m) (hy V' a1 a2 a3))
  obtain ⟨y, hy, aux_sym_2778, y2⟩ := aux_sym_113 (v := V.valuation) (fun m hm => aux_eq_lem_8125 (Nat.cast_ne_zero.2 hm) (natCast_mem V m)
      (by simpa using h2 (m : ℚ)⁻¹)) (fun x : aux_sym_2706 => AuxNs1597 T (aux_sym_5629 T W) x) (fun V' _ _ _ => zero_mem V') cl
    (fun (ι : aux_sym_2706 →ₐ[AuxNs187 T] L) x => x - ι x) (fun ι x y m => by simp; ring) (fun ι x hx => by
      obtain ⟨g, hg⟩ := alg_hom_eq_of_intermediate_field_lem_6 aux_sym_2706 ι
      exact (V.valuation_le_one_iff _).2 (sub_mem (hx V h1 h2 h3) (hg x ▸ hx.aux_decl_416 hw g V h1 h2 h3)))
    (Finset.univ.erase aux_sym_2706.val) fun ι hι => by
      obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := hS V h1 h2 u aux_sym_2706.val ι (Finset.ne_of_mem_erase hι).symm
      exact ⟨b, fun V' a1 a2 _ => aux_iff_lem_386.1 aux_sym_8407 V' a1 a2, aux_sym_6691⟩
  obtain ⟨m, hm⟩ := y2 a ha
  have := add_mem (key _ (cl a y m ha hy) hm) (mul_mem (natCast_mem V m) (key y hy aux_sym_2778))
  simpa using this

theorem Over.aux_decl_142 (hT : AlgebraicIndependent ℚ T) (hO : Over (aux_sym_1037 T) (MvPolynomial.X 0) O) (d0 : δ (T 0) = T 0)
    (d1 : ∀ i, i ≠ 0 → δ (T i) = 0) : (∀ b : AuxNs187 T, ∃ c, δ (algebraMap (AuxNs187 T) L b) = algebraMap (AuxNs187 T) L c) ∧
      (∀ a, O.valuation (δ a) ≤ O.valuation a) ∧ ∀ a, O.valuation a ≤ 1 → O.valuation (δ a) < 1 := by
  have h := hO.aux_decl_54 hT
  have hκ := aux_lem_1971 (aux_lem_30834 hT)
  have hF := h.aux_sym_4111 hκ h.lt (aux_sym_2301 T 0) (c := 1) (by simp)
  have hX := h.over hκ h.lt
  have aux_sym_8253 := eq_of_poly_lem_47 δ (fun x => aux_eq_zero_lem_179 δ d1 (hκ.k x)) d0
  have hL := (of_mvpoly_lem_37 hT hO).aux_decl_142 δ (hX.aux_decl_95 hF prime_X δ (fun x => aux_sym_8253 x ▸ (hX _).1) (by rw [aux_eq_lem_812, d0]))
  exact ⟨hF.aux_sym_1508 δ fun x => ⟨_, aux_sym_8253 x⟩, hL, fun a => lt_of_alg_hom_lem_29 δ (of_mvpoly_lem_37 hT hO).nat hL
    (hX.alg_hom_lt_of_derivation_prime_lem_6 hF prime_X δ fun x => aux_sym_8253 x ▸ (hX _).2.2 (dvd_mul_right _ _))⟩

theorem poly_finrank_le_of_intermediate_field_lem_7 {K L : Type} [Field K] [Field L] [Algebra K L] {E : IntermediateField K L} [FiniteDimensional K E]
    {a : L} (ha : a ∈ E) : (minpoly K a).natDegree ≤ Module.finrank K E := by
  have := minpoly.natDegree_le (A := K) (⟨a, ha⟩ : E)
  rwa [IntermediateField.minpoly_eq] at this

omit [IsAlgClosed L] [Algebra.IsAlgebraic (AuxNs187 T) L] in
theorem aux_sym_2988 {aux_sym_2706 : IntermediateField (AuxNs187 T) L} [FiniteDimensional (AuxNs187 T) aux_sym_2706] {a : L} (ha : a ∈ aux_sym_2706) :
    aux_sym_377 T a ≤ Module.finrank (AuxNs187 T) aux_sym_2706 := poly_finrank_le_of_intermediate_field_lem_7 ha

theorem aux_sym_6083 (ext : auxDef_10730) (refl : mvpolyAevalProdDef_4) (h4 : aux_sym_9345) (aux_sym_10106 : aux_sym_515) (hT : IsTranscendenceBasis ℚ T) (d0 : δ (T 0) = T 0)
    (d1 : ∀ i, i ≠ 0 → δ (T i) = 0) {aux_sym_2706 : IntermediateField (AuxNs187 T) L} [FiniteDimensional (AuxNs187 T) aux_sym_2706] {N C : ℕ}
    (hN : Module.finrank (AuxNs187 T) aux_sym_2706 = N) {J : MvPolynomial (Fin (n + 1)) ℤ} (aux_sym_5952 : ¬ MvPolynomial.X 0 ∣ J)
    (hC : J.totalDegree ≤ C) (hS : AuxNs163 T aux_sym_2706 (T 0 * aux_sym_1037 T J)) (hO : Over (aux_sym_1037 T) (MvPolynomial.X 0) O)
    {B : Finset (aux_sym_2706 →ₐ[AuxNs187 T] L)} (hB : aux_sym_305 O B) (g : (aux_sym_2706 →ₐ[AuxNs187 T] L) → L ≃ₐ[AuxNs187 T] L) (hg : ∀ ι (a : aux_sym_2706), g ι a = ι a)
    (Δ : MvPolynomial (Fin (n + 1)) ℤ) {f : L} (aux_sym_4889 : f ∈ aux_sym_2706) {D D₁ e k : ℕ} {B₀ B₁ : ℝ} (aux_sym_3389 : 1 ≤ B₀) (aux_sym_8407 : 1 ≤ B₁)
    (hf : aux_sym_4240 T f D B₀) (hΔ : aux_sym_4240 T (T 0 ^ e * aux_sym_1037 T Δ * aux_sym_687 δ (aux_sym_2064 N k) f) D₁ B₁) :
    ∃ (c : L) (G : MvPolynomial (Fin n) ℚ) (F : MvPolynomial (Fin n) ℤ),
      O.valuation (∑ ι ∈ B, g ι (aux_sym_687 δ (aux_sym_2064 N k) f) / T 0 ^ k - c) < 1 ∧ (∀ i, G.degreeOf i ≤ D + (C + 1) * k) ∧
      aux_sym_5629 (aux_sym_6666 T) G = aux_sym_1037 (aux_sym_6666 T) (aux_sym_5270 n J) ^ k * c ∧ aux_sym_4958 F D₁ (N * (N * (2 * B₁) ^ N)) ∧
      aux_sym_1037 (aux_sym_6666 T) F = aux_sym_1037 (aux_sym_6666 T) (aux_sym_5270 n Δ) * c := by
  classical
  have h := hO.aux_decl_54 hT.1
  have d := of_mvpoly_lem_37 hT.1 hO
  have hy := aux_lem_30834 hT.1
  have hκ := aux_lem_1971 hy
  obtain ⟨hK, hL, hL'⟩ := hO.aux_decl_142 δ hT.1 d0 d1
  have st : ∀ a (e m : ℕ), a ∈ aux_sym_2706 → e * δ a - m * a ∈ aux_sym_2706 := fun a e m ha =>
    sub_mem (mul_mem (natCast_mem _ e) (aux_lem_3550 δ hK aux_sym_2706 ha)) (mul_mem (natCast_mem _ m) ha)
  have h_step_41757 : ∀ i, T i ∈ aux_sym_2706 := fun i => aux_sym_2706.algebraMap_mem ⟨T i, aux_sym_2301 T i⟩
  set x := aux_sym_687 δ (aux_sym_2064 N k) f with hx
  have aux_sym_4435 : x ∈ aux_sym_2706 := of_finset_lem_86 δ _ st _ aux_sym_4889
  have aux_sym_8180 : ∀ g : L ≃ₐ[AuxNs187 T] L, O.valuation (g x) ≤ O.valuation (T 0) ^ k := fun g => by
    rw [hx, ← eq_of_alg_hom_finset_lem_5 δ g (eq_of_alg_hom_lem_238 δ hK g)]
    refine d.aux_decl_385 δ d0 hL hL' (fun a => ∃ b ∈ aux_sym_2706, a = g b) ?_ ?_ k ⟨f, aux_sym_4889, rfl⟩
      ((O.valuation_le_one_iff _).2 (hO.aux_decl_700 (hf.aux_decl_416 g).1))
    · rintro _ e m ⟨b, hb, rfl⟩
      exact ⟨_, st b e m hb, by simp only [eq_of_alg_hom_lem_238 δ hK g, map_sub, map_mul, map_natCast]⟩
    · rintro _ ⟨b, hb, rfl⟩
      rw [minpoly.algEquiv_eq, ← hN]; exact aux_sym_2988 hb
  have aux_sym_5889 : ∀ g : L ≃ₐ[AuxNs187 T] L, g (x / T 0 ^ k) = g x / T 0 ^ k := fun g => by rw [map_div₀, map_pow, eq_of_alg_hom_lem_170]
  have aux_sym_9475 : ∀ g : L ≃ₐ[AuxNs187 T] L, g x / T 0 ^ k ∈ O := fun g => by
    rw [← O.valuation_le_one_iff, map_div₀, map_pow]; exact div_le_one_of_le₀ (aux_sym_8180 g) zero_le
  set A := ∑ ι ∈ B, g ι x / T 0 ^ k with hA
  have aux_sym_10271 : A ∈ O := sum_mem fun ι _ => aux_sym_9475 _
  obtain ⟨c, hc, l⟩ : ∃ c ∈ AuxNs187 (aux_sym_6666 T), O.valuation (A - c) < 1 := by
    obtain ⟨b, hb⟩ := d.aux_sym_138 hB 1 ⟨_, div_mem aux_sym_4435 (pow_mem (h_step_41757 0) k)⟩ fun σ => by rw [← hg, aux_sym_5889]; exact aux_sym_9475 _
    simp only [← hg, aux_sym_5889, pow_one] at hb
    have hb' : O.valuation (A - b) < 1 := hb.trans_lt d.lt
    obtain ⟨c, hc, l⟩ := h.aux_lt_lem_1144 hκ b (by simpa using sub_mem aux_sym_10271 ((O.valuation_le_one_iff _).1 hb'.le))
    exact ⟨c, hc, by simpa using O.valuation.map_add_lt hb' l⟩
  have aux_sym_9461 : J ≠ 0 := by rintro rfl; exact aux_sym_5952 (dvd_zero _)
  have jJ : aux_sym_1037 T J ≠ 0 := (aux_lem_1971 hT.1).aux_sym_82 aux_sym_9461
  have aux_sym_9673 : aux_sym_1037 T J ∈ AuxNs187 T := aux_sym_8037 _ (aux_sym_2301 T) J
  have aux_sym_2220 : AuxNs1597 T (T 0 * aux_sym_1037 T J) x := by
    have e : T 0 * aux_sym_1037 T J = aux_sym_5629 T (MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X 0 * J)) := by
      rw [mvpoly_aeval_eq_lem_44, MvPolynomial.aeval_map_algebraMap, map_mul, MvPolynomial.aeval_X, aeval_eq_of_mvpoly_lem_140]
    have aux_sym_5737 : MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X 0 * J) ≠ 0 := fun e' =>
      mul_ne_zero h.ne jJ (by rw [e, e', map_zero])
    rw [e] at hS ⊢
    refine (of_finset_lem_86 δ (fun a => a ∈ aux_sym_2706 ∧ AuxNs1597 T _ a) (fun a e m ha => ⟨st a e m ha.1, fun V a1 a2 a3 => ?_⟩) _
      ⟨aux_sym_4889, fun V a1 _ _ => aux_iff_lem_131.1 hf.1 V a1⟩).2
    refine sub_mem (mul_mem (natCast_mem _ e) (AuxNs1597.aux_sym_1508 δ hT.1 (fun i => ?_) aux_sym_5737 hS ⟨a, ha.1⟩ ha.2 V a1 a2 a3))
      (mul_mem (natCast_mem _ m) (ha.2 V a1 a2 a3))
    by_cases hi : i = 0
    · rw [hi, d0]; exact aux_mem_lem_689 T 0
    · rw [d1 i hi]; exact zero_mem _
  have aux_sym_3336 := hκ.aux_sym_82 (ne_zero_of_mvpoly_lem_22 aux_sym_5952)
  have aux_sym_6776 : ∀ V : ValuationSubring L, (∀ x, aux_sym_5629 (aux_sym_6666 T) x ∈ V) → T 0 ∈ V → ∀ i, T i ∈ V := fun V a1 a2 =>
    Fin.cases a2 fun i => by simpa using a1 (MvPolynomial.X i)
  obtain ⟨G, hG⟩ := h.aux_sym_308 δ (aux_lem_3772 (y := aux_sym_6666 T) hy fun _ => .inl rfl) mvpoly_lem_150 d0 d1 aux_sym_9673 (hκ.k _) aux_sym_3336 (hO.aux_lem_21176 J)
    (fun V a1 a2 => aux_sym_8037 V (aux_sym_6776 V a1 a2) J) (fun V a1 a2 => aux_iff_lem_131.1 hf.1 V (aux_sym_6776 V a1 a2)) (aux_sym_2064 N k) k
    (fun V a1 a2 a3 => aux_sym_2220 V (aux_sym_6776 V a1 a2) (fun q => by simpa using a1 (MvPolynomial.C q)) a3) aux_sym_8180 B g hc l
  obtain ⟨r1, r2⟩ := refl _ L (aux_sym_6666 T) hy
  set p := ∏ i, (aux_sym_6666 T i)⁻¹ with hp
  have aux_sym_8905 : p ∈ AuxNs187 (aux_sym_6666 T) := prod_mem fun i _ => inv_mem (aux_sym_2301 _ i)
  have p0 : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hy.ne_zero i)
  have pu := h.one p aux_sym_8905 p0
  have gp : ∀ (g : L ≃ₐ[AuxNs187 T] L), g (aux_sym_687 δ (aux_sym_2064 N k) (p ^ D * f)) = p ^ D * g x := fun g => by
    have : g p = p := g.commutes ⟨p, aux_sym_5500 T aux_sym_8905⟩
    rw [eq_of_finset_lem_280 δ (aux_eq_zero_lem_179 δ d1 (pow_mem aux_sym_8905 D)), map_mul, map_pow, this]
  have inf : ∀ V : ValuationSubring L, (∀ x, aux_sym_5629 (fun i => (aux_sym_6666 T i)⁻¹) x ∈ V) → T 0 ∈ V →
      p ∈ V ∧ (∀ i, T i * p ∈ V) ∧ aux_sym_1037 T J * p ^ C ∈ V ∧ p ^ D * f ∈ V := fun V a1 a2 => by
    have a3 : ∀ i, (aux_sym_6666 T i)⁻¹ ∈ V := fun i => by simpa using a1 (MvPolynomial.X i)
    have aux_sym_1632 : p ∈ V := prod_mem fun i _ => a3 i
    have aux_sym_6438 : ∀ i, T i * p ∈ V := Fin.cases (mul_mem a2 aux_sym_1632) fun i => by
      rw [hp, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_inv_cancel_left₀ (hy.ne_zero i)]
      exact prod_mem fun i _ => a3 i
    have vp : 0 < V.valuation p := zero_lt_iff.2 (V.valuation.ne_zero_iff.2 p0)
    have g1 : 1 ≤ (V.valuation p)⁻¹ := (one_le_inv₀ vp).2 ((V.valuation_le_one_iff _).2 aux_sym_1632)
    have g2 : ∀ i, V.valuation (T i) ≤ (V.valuation p)⁻¹ := fun i => by
      rw [← one_mul (V.valuation p)⁻¹, le_mul_inv_iff₀ vp, ← map_mul]; exact (V.valuation_le_one_iff _).2 (aux_sym_6438 i)
    have aux_sym_8244 : ∀ (a : L) (m : ℕ), V.valuation a ≤ (V.valuation p)⁻¹ ^ m → a * p ^ m ∈ V := fun a m ha => by
      rw [← V.valuation_le_one_iff, map_mul, map_pow]
      exact (mul_le_mul' ha le_rfl).trans_eq (by rw [← mul_pow, inv_mul_cancel₀ vp.ne', one_pow])
    exact ⟨aux_sym_1632, aux_sym_6438, aux_sym_8244 _ _ (le_of_mvpoly_lem_130 g1 g2 hC), mul_comm f _ ▸ aux_sym_8244 _ _ ((aux_sym_10106 _ L T hT f D B₀ aux_sym_3389).1 hf V _ g1 g2)⟩
  obtain ⟨G', hG'⟩ := h.aux_sym_308 δ (aux_lem_3772 (y := aux_sym_6666 T) r1 fun _ => .inr rfl) mvpoly_lem_150 d0 d1 (f := p ^ D * f) (c := p ^ D * c)
    (mul_mem aux_sym_9673 (pow_mem (aux_sym_5500 T aux_sym_8905) (C + 1))) (mul_mem (hκ.k (aux_sym_5270 n J)) (pow_mem aux_sym_8905 (C + 1)))
    (mul_ne_zero aux_sym_3336 (pow_ne_zero _ p0)) (by rw [← sub_mul, map_mul, map_pow, pu, one_pow, mul_one]; exact hO.aux_lem_21176 J)
    (fun V a1 a2 => by rw [pow_succ, ← mul_assoc]; exact mul_mem (inf V a1 a2).2.2.1 (inf V a1 a2).1)
    (fun V a1 a2 => (inf V a1 a2).2.2.2) (aux_sym_2064 N k) k
    (fun V a1 a2 a3 => by
      obtain ⟨aux_sym_7635, aux_sym_4725, aux_sym_5959, -⟩ := inf V a1 a2
      have z0 := h.ne
      have aux_sym_6145 : p⁻¹ ∈ V := by
        convert mul_mem (mul_mem a2 aux_sym_5959) a3 using 1; field_simp; ring
      rw [eq_of_finset_lem_280 δ (aux_eq_zero_lem_179 δ d1 (pow_mem aux_sym_8905 D))]
      refine mul_mem (pow_mem aux_sym_7635 D) (aux_sym_2220 V (fun i => ?_) (fun q => by simpa using a1 (MvPolynomial.C q)) ?_)
      · simpa [p0] using mul_mem (aux_sym_4725 i) aux_sym_6145
      · convert mul_mem (pow_mem aux_sym_7635 (C + 1)) a3 using 1; field_simp)
    (fun g => by rw [gp, map_mul, map_pow, pu, one_pow, one_mul]; exact aux_sym_8180 g) B g (mul_mem (pow_mem aux_sym_8905 D) hc) (by
      simp only [gp, mul_div_assoc, ← Finset.mul_sum]
      rwa [← mul_sub, map_mul, map_pow, pu, one_pow, one_mul])
  have aux_sym_8921 := (r2 G (D + (C + 1) * k)).2 ⟨G', by
    rw [← mvpoly_aeval_eq_lem_44, ← mvpoly_aeval_eq_lem_44, hG, hG']; ring⟩
  have aux_sym_10896 : T 0 ^ (e + k) * (aux_sym_1037 T Δ * (x / T 0 ^ k)) = T 0 ^ e * aux_sym_1037 T Δ * x := by
    have := h.ne; field_simp; ring
  have ga : ∀ g : L ≃ₐ[AuxNs187 T] L, g (aux_sym_1037 T Δ * (x / T 0 ^ k)) = aux_sym_1037 T Δ * (g x / T 0 ^ k) := fun g => by
    rw [map_mul, aux_sym_5889, (aux_lem_1971 hT.1).aux_decl_416]
  have aux_sym_7132 : aux_sym_1037 T Δ * (x / T 0 ^ k) ∈ aux_decl_700 T := aux_iff_lem_1957.2 ((aux_lem_1971 hT.1).aux_lem_4247 (MvPolynomial.X 0) (e + k)
    (by rw [← aux_iff_lem_1957, aeval_eq_of_mvpoly_lem_140, MvPolynomial.aeval_X, aux_sym_10896]; exact hΔ.1) fun π hπ aux_sym_3308 =>
      ⟨O, hO.aux_lem_58 MvPolynomial.X_prime hπ aux_sym_3308, fun g => ga g ▸ mul_mem (hO Δ).1 (aux_sym_9475 g)⟩)
  have dl := (aux_sym_2988 (mul_mem (aux_sym_8037 aux_sym_2706 h_step_41757 Δ) (div_mem aux_sym_4435 (pow_mem (h_step_41757 0) k)))).trans_eq hN
  have s1 := ((h4 _ L T hT _ D₁ B₁ aux_sym_8407).2.2 0 (e + k) aux_sym_7132 (aux_sym_10896 ▸ hΔ)).mono le_rfl (B' := N * (2 * B₁) ^ N)
    (mul_le_mul (Nat.cast_le.2 dl) (pow_le_pow_right₀ (by linarith) dl) (by positivity) (by positivity))
  have aux_sym_519 : B.card ≤ N := (Finset.card_le_univ B).trans_eq ((AlgHom.card (AuxNs187 T) aux_sym_2706 L).trans hN)
  have s2 := (aux_sym_4240.aux_sym_39 B fun ι _ => s1.aux_decl_416 (g ι)).mono le_rfl (B' := N * (N * (2 * B₁) ^ N))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 aux_sym_519) (by positivity))
  simp only [ga, ← Finset.mul_sum] at s2
  have aux_sym_1247 : O.valuation (aux_sym_1037 T Δ * A - aux_sym_1037 (aux_sym_6666 T) (aux_sym_5270 n Δ) * c) < 1 := by
    rw [show aux_sym_1037 T Δ * A - aux_sym_1037 (aux_sym_6666 T) (aux_sym_5270 n Δ) * c = (aux_sym_1037 T Δ - aux_sym_1037 (aux_sym_6666 T) (aux_sym_5270 n Δ)) * A + aux_sym_1037 (aux_sym_6666 T) (aux_sym_5270 n Δ) * (A - c)
      by ring]
    refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 aux_sym_10271)) (hO.aux_lem_21176 Δ)
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h.aux_sym_208 (hκ.k _)))) l
  obtain ⟨F, hF⟩ := h.aux_eq_lem_5902 hκ h.lt ((aux_sym_10118 _).2 fun V hV => aux_iff_lem_131.1 s2.1 V
    (Fin.cases (by simpa using hV X) fun i => by simpa using hV (Polynomial.C (MvPolynomial.X i))))
    (mul_mem (hκ.k _) hc) aux_sym_1247
  exact ⟨c, G, F, l, aux_sym_8921, hG, h.aux_sym_6938 ext hT.1 s2 (hF ▸ aux_sym_1247), hF⟩

end aux_sym_9078.aux_sym_3096
