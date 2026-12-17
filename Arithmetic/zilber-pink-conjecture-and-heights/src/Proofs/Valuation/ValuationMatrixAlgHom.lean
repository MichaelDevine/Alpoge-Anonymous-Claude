import Proofs.Valuation.ValuationMatrixLinearMap2

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_6397
open Matrix aux_sym_9078 aux_sym_9078.aux_sym_6397 aux_sym_2832.aux_sym_7288
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_178 aux_sym_106 aux_sym_10109 aux_sym_10798 AuxNs369)
variable {g r : ℕ}

section aux_sym_8699
variable {M : ℕ} {c₀ : aux_sym_6119 g M} {T : aux_sym_3628 (g + r)}
abbrev complexDef_371 (c₀ : aux_sym_6119 g M) (T : aux_sym_3628 (g + r)) (c : aux_sym_3063 g r M) : ℂ := F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T c
lemma aux_lem_32302 (H : auxDef_1105) {L : ℕ} (h_step_43083 : L ≠ 0) (hT : T ∈ aux_sym_10858 g r) (h0 : aux_sym_2832.co M T (none, c₀) ≠ 0) :
    aux_sym_10453 (2 * L) (aux_sym_10798 (2 * L)) (aux_sym_2578 L c₀ T) ∧ aux_sym_6166 (2 * L) (aux_sym_2578 L c₀ T) := by
  have S := H g r (2 * L) (by omega) T hT
  rw [show ((2 * L : ℕ) : ℤ) = 2 * L by push_cast; rfl] at S
  have e : aux_sym_2578 L c₀ T = fun a => (aux_sym_2832.co M T (none, c₀))⁻¹ * aux_sym_376 T fun i => (a i : ℚ) / (2 * (2 * L : ℕ)) := by
    ext a; rw [aux_sym_2578, div_eq_inv_mul]; congr 2; ext i; push_cast; ring
  rw [e]
  exact ⟨(aux_lem_5333 S).smul _, fun a => (S.nz a).imp fun m hm => mul_ne_zero (inv_ne_zero h0) hm⟩
lemma aux_eq_lem_6805 {k : ℕ} (aux_sym_5270 : k ≠ 0) (L : ℕ) (y : AuxStruct24 (g + r)) : aux_sym_2578 (k * L) c₀ T ((k : ℤ) • y) = aux_sym_2578 L c₀ T y := by
  rw [aux_sym_2578, aux_sym_2578]; congr 2; ext i
  have : (k : ℚ) ≠ 0 := by exact_mod_cast aux_sym_5270
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [mul_left_comm, mul_div_mul_left _ _ this]
lemma aux_lem_9567 {k L : ℕ} (hM : M = 4 * k) (h_step_43083 : L ≠ 0) (o : aux_sym_6554 r) (c : aux_sym_6119 g M) (aux_sym_5270 : k ≠ 0) :
    aux_sym_2578 (k * L) c₀ T ((L : ℤ) • aux_decl_220 (fun i => ((c i : ℕ) : ℤ)) + (4 * (k * L) : ℤ) • -aux_sym_8790 g (aux_sym_6534 o)) = complexDef_371 c₀ T (o, c) := by
  rw [aux_sym_2578, complexDef_371, F.aux_sym_138]; congr 1
  rw [aux_sym_2832.co]; congr 1; ext i
  have h1 : (L : ℚ) ≠ 0 := by exact_mod_cast h_step_43083
  have h2 : (k : ℚ) ≠ 0 := by exact_mod_cast aux_sym_5270
  have h3 : (M : ℚ) = 4 * k := by exact_mod_cast hM
  obtain ⟨i, rfl⟩ := (aux_sym_7858 g r).surjective i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, aux_decl_220, aux_sym_8790, Function.comp_apply, Equiv.symm_apply_apply]
  rcases i with (i | i) | j | j
  · simp [aux_sym_7858, h3]; field_simp
  · simp [aux_sym_7858, h3]; field_simp
  · simp [aux_sym_7858]
  · rcases o with _ | p
    · simp [aux_sym_7858, aux_sym_6534]
    · by_cases c : j = p.1.1 ∨ j = p.1.2
      · simp [aux_sym_7858, aux_sym_6534, c]; field_simp
      · simp [aux_sym_7858, aux_sym_6534, c]
lemma aux_ne_zero_lem_175 (H : auxDef_1105) (hT : T ∈ aux_sym_10858 g r) (h0 : aux_sym_2832.co M T (none, c₀) ≠ 0) {k L : ℕ} (hM : M = 4 * k) (h_step_43083 : L ≠ 0)
    (aux_sym_5270 : k ≠ 0) (o : aux_sym_6554 r) (c : AuxStruct24 g) : ∃ (c' : aux_sym_6119 g M) (n : ℕ), n ≠ 0 ∧
      aux_sym_2578 (k * L) c₀ T ((L : ℤ) • aux_decl_220 c + (4 * (k * L) : ℤ) • -aux_sym_8790 g (aux_sym_6534 o)) ^ n = complexDef_371 c₀ T (o, c') ^ n := by
  have S := (aux_lem_32302 H (mul_ne_zero aux_sym_5270 h_step_43083) hT h0).1
  have M0 : (0 : ℤ) < M := by omega
  let c' : aux_sym_6119 g M := fun i => ⟨(c i % M).toNat, by
    have := Int.emod_lt_of_pos (c i) M0
    have := Int.emod_nonneg (c i) M0.ne'
    omega⟩
  have e : c = (fun i => ((c' i : ℕ) : ℤ)) + (4 * k : ℤ) • fun i => c i / M := by
    ext i
    simp only [c', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.toNat_of_nonneg (Int.emod_nonneg (c i) M0.ne')]
    rw [show (4 * k : ℤ) = M by omega, Int.emod_add_mul_ediv]
  refine ⟨c', 8 * (2 * ((k * L : ℕ) : ℤ)).natAbs ^ 2, ?_, ?_⟩
  · have : 0 < (2 * ((k * L : ℕ) : ℤ)).natAbs := by have := mul_ne_zero aux_sym_5270 h_step_43083; omega
    positivity
  · have : (L : ℤ) • aux_decl_220 c + (4 * (k * L) : ℤ) • -aux_sym_8790 g (aux_sym_6534 o) = (L : ℤ) • aux_decl_220 (fun i => ((c' i : ℕ) : ℤ)) +
        (4 * (k * L) : ℤ) • -aux_sym_8790 g (aux_sym_6534 o) + (2 * (2 * ((k * L : ℕ) : ℤ))) • aux_decl_220 fun i => c i / M := by
      conv_lhs => rw [e]
      push_cast; (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module
    rw [this, S.aux_sym_5201, mul_pow, aux_eq_lem_25 S.pure, one_mul, aux_lem_9567 hM h_step_43083 o c' aux_sym_5270]
lemma aux_ne_zero_lem_1147 (H : auxDef_1105) (hT : T ∈ aux_sym_10858 g r) (h0 : aux_sym_2832.co M T (none, c₀) ≠ 0) {k L : ℕ} (hM : M = 4 * k) (h_step_43083 : L ≠ 0)
    (aux_sym_5270 : k ≠ 0) (o : aux_sym_6554 r) (c : AuxStruct24 g) : ∃ (c' : aux_sym_6119 g M) (n : ℕ), n ≠ 0 ∧
      aux_sym_2578 L c₀ T ((L : ℤ) • aux_decl_220 c + (L : ℤ) • (4 : ℤ) • -aux_sym_8790 g (aux_sym_6534 o)) ^ n = complexDef_371 c₀ T (o, c') ^ n := by
  have := aux_ne_zero_lem_175 H hT h0 hM h_step_43083 aux_sym_5270 o ((k : ℤ) • c)
  rwa [show (L : ℤ) • aux_decl_220 ((k : ℤ) • c) + (4 * (k * L) : ℤ) • -aux_sym_8790 g (aux_sym_6534 o) =
    (k : ℤ) • ((L : ℤ) • aux_decl_220 c + (L : ℤ) • (4 : ℤ) • -aux_sym_8790 g (aux_sym_6534 o)) by (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module, aux_eq_lem_6805 aux_sym_5270] at this
lemma aux_eq_zero_lem_67 : aux_sym_8790 g (aux_sym_6534 (none : aux_sym_6554 r)) = 0 := aux_eq_lem_5151 (by simp) (by simp) (by rw [aux_eq_lem_13966, map_zero]; rfl)
lemma eq_of_valuation_lem_108 {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {a b : F} {n : ℕ}
    (n0 : n ≠ 0) (e : a ^ n = b ^ n) : v a = v b :=
  (pow_left_inj₀ zero_le' zero_le' n0).1 (by rw [← map_pow, ← map_pow, e])

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
def AuxNs194 (c₀ : aux_sym_6119 g M) (T : aux_sym_3628 (g + r)) : Prop := ∀ L : ℕ, L ≠ 0 → aux_sym_9078.aux_sym_6091.aux_sym_8606 v L fun a => aux_sym_2578 L c₀ T (aux_decl_220 a)
lemma aux_eq_lem_13075 (H : auxDef_1105) (hT : T ∈ aux_sym_10858 g r) (h0 : aux_sym_2832.co M T (none, c₀) ≠ 0) {k L : ℕ} (hM : M = 4 * k) (h_step_43083 : L ≠ 0)
    (aux_sym_5270 : k ≠ 0) (c : AuxStruct24 g) : ∃ c', v (aux_sym_2578 L c₀ T (aux_decl_220 ((L : ℤ) • c))) = v (complexDef_371 c₀ T (none, c')) := by
  obtain ⟨c', n, n0, e⟩ := aux_ne_zero_lem_1147 H hT h0 hM h_step_43083 aux_sym_5270 none c
  rw [aux_eq_zero_lem_67, neg_zero, smul_zero, smul_zero, add_zero, ← aux_eq_lem_2012] at e
  exact ⟨c', eq_of_valuation_lem_108 v n0 e⟩
lemma aux_lem_2084 (H : auxDef_1105) (hT : T ∈ aux_sym_10858 g r) (h0 : aux_sym_2832.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (aux_sym_5270 : k ≠ 0)
    (h1 : ∀ c, v (complexDef_371 c₀ T (none, c)) ≤ 1) (h2 : ∀ a, ∃ c, aux_sym_9078.aux_sym_6091.AuxNs2220 a c ∧ v (complexDef_371 c₀ T (none, c)) = 1) :
    AuxNs194 v c₀ T := fun L h_step_43083 a => by
  refine ⟨by obtain ⟨c', e⟩ := aux_eq_lem_13075 v H hT h0 hM h_step_43083 aux_sym_5270 a; exact e.trans_le (h1 c'), ?_⟩
  obtain ⟨c, hc, e⟩ := h2 a
  choose m hm using hc
  refine ⟨m, ?_⟩
  have : (fun i => ((c i : ℕ) : ℤ)) = (k : ℤ) • (a + (2 : ℤ) • m) := by
    ext i
    have := hm i
    rw [show (M : ℤ) = 4 * k by omega] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  refine Eq.trans ?_ e
  beta_reduce
  rw [← aux_lem_9567 hM h_step_43083 none c aux_sym_5270, this, aux_eq_zero_lem_67, ← aux_eq_lem_6805 aux_sym_5270 L]
  congr 2; (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module
lemma aux_eq_lem_558 (H : auxDef_1105) (hT : T ∈ aux_sym_10858 g r) (h0 : aux_sym_2832.co M T (none, c₀) ≠ 0) (h2 : v 2 = 1) (G : AuxNs194 v c₀ T) {L : ℕ}
    (h_step_43083 : L ≠ 0) {ψ : AuxStruct24 (g + r) → Γ} (t : aux_sym_2464 (2 * L) (fun a => v (aux_sym_2578 L c₀ T a)) ψ) (a : AuxStruct24 g) : ψ (aux_decl_220 a) = 1 := by
  obtain ⟨S, N⟩ := aux_lem_32302 H h_step_43083 hT h0
  have k := aux_lem_3782 v S.pure N.aux_lem_276 (by omega) h2 (G L h_step_43083)
  obtain ⟨m, hm⟩ := t.ex (aux_decl_220 a)
  obtain ⟨m', hm'⟩ := (k a).2
  refine le_antisymm ?_ (hm'.symm.le.trans (t.aux_sym_4613 (aux_decl_220 a) (aux_decl_220 (a + (2 * L : ℤ) • m')) m' (by rw [aux_eq_lem_14170, aux_eq_lem_2012])))
  rw [← hm, ← aux_eq_lem_2012, ← aux_eq_lem_14170]; exact (k _).1
lemma aux_eq_lem_11204 (H : auxDef_1105) (hT : T ∈ aux_sym_10858 g r) (h0 : aux_sym_2832.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (aux_sym_5270 : k ≠ 0)
    (h2 : v 2 = 1) (G : AuxNs194 v c₀ T) {L : ℕ} (h_step_43083 : L ≠ 0) {ψ : AuxStruct24 (g + r) → Γ}
    (t : aux_sym_2464 (2 * L) (fun a => v (aux_sym_2578 L c₀ T a)) ψ) (o : aux_sym_6554 r) (c : aux_sym_6119 g M)
    (hc : ∀ c', v (complexDef_371 c₀ T (o, c')) ≤ v (complexDef_371 c₀ T (o, c))) :
    ψ ((4 : ℤ) • aux_sym_8790 g (aux_sym_6534 o)) ^ L ^ 2 = v (complexDef_371 c₀ T (o, c)) := by
  have h_step_24209 := mul_ne_zero aux_sym_5270 h_step_43083
  obtain ⟨S, N⟩ := aux_lem_32302 H h_step_24209 hT h0
  obtain ⟨ψ', t'⟩ := S.aux_decl_176 v N (by omega) h2
  rw [← t.pow (by omega) (aux_eq_lem_558 v H hT h0 h2 G h_step_43083 t), ← t.aux_sym_191]
  apply le_antisymm
  · obtain ⟨m, hm⟩ := t.ex (-((L : ℤ) • (4 : ℤ) • aux_sym_8790 g (aux_sym_6534 o)))
    obtain ⟨c', n, n0, e⟩ := aux_ne_zero_lem_1147 H hT h0 hM h_step_43083 aux_sym_5270 o ((2 : ℤ) • m)
    rw [← hm]
    refine le_trans (le_of_eq ?_) ((eq_of_valuation_lem_108 v n0 e).trans_le (hc c'))
    congr 2; (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module
  · rw [← aux_lem_9567 hM h_step_43083 o c aux_sym_5270]
    refine (t'.aux_sym_4613 ((4 * (k * L) : ℤ) • -aux_sym_8790 g (aux_sym_6534 o) + aux_decl_220 ((L : ℤ) • fun i => ((c i : ℕ) : ℤ))) _ 0 (by (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module)).trans ?_
    rw [t'.shift (by omega) (aux_eq_lem_558 v H hT h0 h2 G h_step_24209 t')]
    obtain ⟨m, hm⟩ := t'.ex ((4 * (k * L) : ℤ) • -aux_sym_8790 g (aux_sym_6534 o))
    rw [← hm]
    refine le_trans (le_of_eq ?_) (t.le _ m)
    beta_reduce
    rw [← aux_eq_lem_6805 aux_sym_5270 L]
    congr 2; push_cast; module
lemma aux_le_lem_8651 (H : auxDef_1105) (hT : T ∈ aux_sym_10858 g r) (h0 : aux_sym_2832.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (aux_sym_5270 : k ≠ 0)
    (h2 : v 2 = 1) (G : AuxNs194 v c₀ T) (h1 : ∀ o c, (∀ c', v (complexDef_371 c₀ T (o, c')) ≤ v (complexDef_371 c₀ T (o, c))) →
      v (complexDef_371 c₀ T (o, c)) ≠ 0 → v (complexDef_371 c₀ T (o, c)) = 1) {L : ℕ} (h_step_43083 : L ≠ 0) (a : AuxStruct24 (g + r)) :
    v (aux_sym_2578 L c₀ T a) ≤ 1 ∧ ∃ m, v (aux_sym_2578 L c₀ T (a + (2 * L : ℤ) • aux_decl_220 m)) = 1 := by
  obtain ⟨S, N⟩ := aux_lem_32302 H h_step_43083 hT h0
  obtain ⟨ψ, t⟩ := S.aux_decl_176 v N (by omega) h2
  have p := aux_eq_lem_558 v H hT h0 h2 G h_step_43083 t
  have := t.all (by omega) p (fun o => by
    have : Nonempty (aux_sym_6119 g M) := ⟨c₀⟩
    obtain ⟨c, hc⟩ := Finite.exists_max fun c => v (complexDef_371 c₀ T (o, c))
    have e := aux_eq_lem_11204 v H hT h0 hM aux_sym_5270 h2 G h_step_43083 t o c hc
    rw [h1 o c hc (e ▸ pow_ne_zero _ (t.ne _)), show (4 : ℤ) = (4 : ℕ) from rfl, t.pow (by omega) p, ← pow_mul] at e
    exact (pow_eq_one_iff_of_nonneg zero_le' (by positivity)).1 e) a
  exact ⟨this ▸ t.aux_sym_4613 a a 0 (by (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module), this ▸ t.ex a⟩
lemma aux_lem_6723 (H : auxDef_1105) (hT : T ∈ aux_sym_10858 g r) (h0 : aux_sym_2832.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (aux_sym_5270 : k ≠ 0)
    (ha : ∀ c, IsAlgebraic ℚ (complexDef_371 c₀ T c)) {L : ℕ} (h_step_43083 : L ≠ 0) (a : AuxStruct24 (g + r)) : IsAlgebraic ℚ (aux_sym_2578 L c₀ T a) := by
  have : IsIntegral (algebraicClosure ℚ ℂ) (aux_sym_2578 L c₀ T a) :=
    (aux_sym_3096.aux_sym_10118 (algebraMap (algebraicClosure ℚ ℂ) ℂ)).2 fun O hO => by
      have le : ∀ x, IsAlgebraic ℚ x → O.valuation x ≤ 1 := fun x hx =>
        (O.valuation_le_one_iff x).2 (hO ⟨x, mem_algebraicClosure_iff.2 hx⟩)
      have one : ∀ x, IsAlgebraic ℚ x → O.valuation x ≠ 0 → O.valuation x = 1 := fun x hx x0 =>
        le_antisymm (le x hx) ((inv_le_one₀ (zero_lt_iff.2 x0)).1 (map_inv₀ O.valuation x ▸ le _ hx.inv))
      refine (O.valuation_le_one_iff _).1 (aux_le_lem_8651 O.valuation H hT h0 hM aux_sym_5270 (one 2 (isAlgebraic_nat 2) (by simp))
        (fun L h_step_43083 c => ⟨?_, ?_⟩) (fun o c _ => one _ (ha _)) h_step_43083 a).1
      · obtain ⟨c', e⟩ := aux_eq_lem_13075 O.valuation H hT h0 hM h_step_43083 aux_sym_5270 c
        exact e.trans_le (le _ (ha _))
      · obtain ⟨m, hm⟩ := (aux_lem_32302 H h_step_43083 hT h0).2.aux_lem_276 ((L : ℤ) • c)
        obtain ⟨c', e⟩ := aux_eq_lem_13075 O.valuation H hT h0 hM h_step_43083 aux_sym_5270 (c + (2 : ℤ) • m)
        rw [show (L : ℤ) • (c + (2 : ℤ) • m) = (L : ℤ) • c + (2 * L : ℤ) • m by module] at e
        exact ⟨m, e.trans (one _ (ha _) (by rw [← e]; exact (Valuation.ne_zero_iff _).2 hm))⟩
  exact this.isAlgebraic.restrictScalars ℚ
lemma ne_zero_of_complex_lem_87 {O : ValuationSubring ℂ} (G : AuxStruct77 c₀ T O) : aux_sym_2832.co M T (none, c₀) ≠ 0 := fun e => by
  obtain ⟨-, U, hU, h⟩ := G
  obtain ⟨c, hc⟩ := hU.2 none
  simpa [F.aux_sym_138, e] using h _ hc
lemma le_of_complex_lem_18 (H : auxDef_1105) (hT : T ∈ aux_sym_10858 g r) {k : ℕ} (hM : M = 4 * k) (aux_sym_5270 : k ≠ 0) {O : ValuationSubring ℂ}
    (h2 : O.valuation 2 = 1) (G : AuxStruct77 c₀ T O) {L : ℕ} (h_step_43083 : L ≠ 0) (a : AuxStruct24 (g + r)) :
    O.valuation (aux_sym_2578 L c₀ T a) ≤ 1 ∧ ∃ m, O.valuation (aux_sym_2578 L c₀ T (a + (2 * L : ℤ) • aux_decl_220 m)) = 1 := by
  have h0 := ne_zero_of_complex_lem_87 G
  obtain ⟨h1, U, ⟨⟨U₀, q, hq⟩, hU⟩, h⟩ := G
  have le := fun c => (O.valuation_le_one_iff _).2 (h1 c)
  refine aux_le_lem_8651 _ H hT h0 hM aux_sym_5270 h2 (aux_lem_2084 _ H hT h0 hM aux_sym_5270 (fun c => le _) fun a => ?_) (fun o c hc _ => ?_) h_step_43083 a
  · obtain ⟨c, h1, h2⟩ := q.2 a
    exact ⟨c, h2, h _ (hq c h1)⟩
  · obtain ⟨c', h1⟩ := hU o
    exact le_antisymm (le _) ((h _ h1).symm.le.trans (hc c'))
end aux_sym_8699

section inj
variable {F : Type} [Field F] {l : ℤ} {ζ : ℤ → F} {u : AuxStruct24 (g + r) → F}
def aux_sym_3730 (ζ : ℤ → F) (u : AuxStruct24 (g + r) → F) (x : AuxStruct24 (g + r)) (c : AuxStruct24 g) : F := ζ (aux_sym_251 x (aux_decl_220 c)) * u (aux_decl_220 c + x)
lemma sum_lem_212 (S : aux_sym_10453 (2 * l) ζ u) (x y : AuxStruct24 (g + r)) (a b c s : AuxStruct24 g) :
    2 ^ g * (aux_sym_3730 ζ u (x + y) (l • a) * aux_sym_3730 ζ u (x - y) (l • b) * u (aux_decl_220 (l • c)) *
      u (aux_decl_220 (l • ((2 : ℤ) • s - a - b - c)))) =
      ∑ m : aux_sym_6975 g → Fin 2, ζ (16 * l ^ 2 * S.aux_sym_4782.choose m - 4 * l ^ 2 * aux_sym_251 (aux_decl_220 s : AuxStruct24 (g + r)) (aux_decl_220 (aux_sym_106 m))) *
        (aux_sym_3730 ζ u y (l • (a - s + (2 : ℤ) • aux_sym_106 m)) * aux_sym_3730 ζ u y (l • (s - b - (2 : ℤ) • aux_sym_106 m)) *
          aux_sym_3730 ζ u x (l • (s - c - (2 : ℤ) • aux_sym_106 m)) * aux_sym_3730 ζ u x (l • (a + b + c - s - (2 : ℤ) • aux_sym_106 m))) := by
  have R := S.aux_sym_4782.choose_spec (aux_decl_220 (l • a) + (x + y)) (aux_decl_220 (l • b) + (x - y)) (aux_decl_220 (l • c))
    (aux_decl_220 (l • ((2 : ℤ) • s - a - b - c))) (-(l • aux_decl_220 s) - x) (by (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module)
  have R' := congrArg (fun t => ζ (aux_sym_251 (x + y) (aux_decl_220 (l • a))) * ζ (aux_sym_251 (x - y) (aux_decl_220 (l • b))) * t) R
  simp only [Finset.mul_sum] at R'
  refine Eq.trans (by simp only [aux_sym_3730]; ring) (R'.trans (Finset.sum_congr rfl fun m _ => ?_))
  have e1 : aux_decl_220 (l • a) + (x + y) + (-(l • aux_decl_220 s) - x) + (2 * l) • aux_decl_220 (aux_sym_106 m) =
    aux_decl_220 (l • (a - s + (2 : ℤ) • aux_sym_106 m)) + y := by (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module
  have e2 : aux_decl_220 (l • b) + (x - y) + (-(l • aux_decl_220 s) - x) + (2 * l) • aux_decl_220 (aux_sym_106 m) =
    -(aux_decl_220 (l • (s - b - (2 : ℤ) • aux_sym_106 m)) + y) := by (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module
  have aux_sym_7858 : aux_decl_220 (l • c) + (-(l • aux_decl_220 s) - x) + (2 * l) • aux_decl_220 (aux_sym_106 m) = -(aux_decl_220 (l • (s - c - (2 : ℤ) • aux_sym_106 m)) + x) := by (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module
  have aux_sym_755 : aux_decl_220 (l • ((2 : ℤ) • s - a - b - c)) + (-(l • aux_decl_220 s) - x) + (2 * l) • aux_decl_220 (aux_sym_106 m) =
    -(aux_decl_220 (l • (a + b + c - s - (2 : ℤ) • aux_sym_106 m)) + x) := by (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module
  rw [e1, e2, aux_sym_7858, aux_sym_755, S.even, S.even, S.even]
  have z : ζ (aux_sym_251 (x + y) (aux_decl_220 (l • a))) * ζ (aux_sym_251 (x - y) (aux_decl_220 (l • b))) *
      ζ (4 * (2 * l) ^ 2 * S.aux_sym_4782.choose m + 2 * (2 * l) * aux_sym_251 (-(l • aux_decl_220 s) - x) (aux_decl_220 (aux_sym_106 m))) =
      ζ (16 * l ^ 2 * S.aux_sym_4782.choose m - 4 * l ^ 2 * aux_sym_251 (aux_decl_220 s : AuxStruct24 (g + r)) (aux_decl_220 (aux_sym_106 m))) *
        ζ (aux_sym_251 y (aux_decl_220 (l • (a - s + (2 : ℤ) • aux_sym_106 m)))) * ζ (aux_sym_251 y (aux_decl_220 (l • (s - b - (2 : ℤ) • aux_sym_106 m)))) *
          ζ (aux_sym_251 x (aux_decl_220 (l • (s - c - (2 : ℤ) • aux_sym_106 m)))) * ζ (aux_sym_251 x (aux_decl_220 (l • (a + b + c - s - (2 : ℤ) • aux_sym_106 m)))) := by
    simp only [← S.pure.aux_sym_7340]; congr 1
    simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_2012, aux_eq_lem_9358, aux_eq_lem_2747, aux_eq_lem_3595, aux_eq_lem_13305, aux_eq_lem_9258, aux_eq_lem_6916, aux_eq_lem_12349]; ring
  simp only [aux_sym_3730]
  linear_combination (u (aux_decl_220 (l • (a - s + (2 : ℤ) • aux_sym_106 m)) + y) * u (aux_decl_220 (l • (s - b - (2 : ℤ) • aux_sym_106 m)) + y) *
    u (aux_decl_220 (l • (s - c - (2 : ℤ) • aux_sym_106 m)) + x) * u (aux_decl_220 (l • (a + b + c - s - (2 : ℤ) • aux_sym_106 m)) + x)) * z
lemma aux_lem_27807 (L : ℕ) (hL : Odd L) (S : aux_sym_10453 (2 * L) ζ u) (H : aux_sym_6166 (2 * L) u) (h2 : (2 : F) ≠ 0) (hP : AuxNs369 L ζ)
    {x x' : AuxStruct24 (g + r)} (hw : wt (x - x') = 0) {κ : F} (hx : ∀ c, aux_sym_3730 ζ u x ((L : ℤ) • c) = κ * aux_sym_3730 ζ u x' ((L : ℤ) • c))
    (i : aux_sym_6975 g) : (L : ℤ) ∣ pp (x - x') i := by
  obtain ⟨a, ha⟩ : ∃ a, aux_sym_3730 ζ u (x + x') ((L : ℤ) • a) ≠ 0 := by
    obtain ⟨m, hm⟩ := H (x + x')
    refine ⟨(2 : ℤ) • m, mul_ne_zero (aux_lem_5595 S.pure _).ne_zero ?_⟩
    rwa [show aux_decl_220 ((L : ℤ) • (2 : ℤ) • m) + (x + x') = x + x' + (2 * L : ℤ) • aux_decl_220 m by (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module]
  have w : ∀ d : AuxStruct24 (g + r), wt d = 0 → ∀ c, W ζ (fun a => u (aux_decl_220 a)) (pp d) c = aux_sym_3730 ζ u d c := fun d hd c => by
    have := S.low (aux_decl_220 (c + pp d)) (d - aux_decl_220 (pp d)) (by simp) (by simp [hd])
    rw [aux_eq_lem_12269, map_sub, aux_eq_lem_9220, sub_self, aux_eq_zero_lem_1293, S.pure.z0, one_mul,
      show aux_decl_220 (c + pp d) + (d - aux_decl_220 (pp d)) = aux_decl_220 c + d by (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module] at this
    rw [W, aux_sym_3730, aux_eq_lem_12269, this]
  have := inj L hL S.pure H.aux_lem_276 h2 hP (x := pp (x - x')) (x' := pp (x' - x'))
    (κ := κ ^ 2 * aux_sym_3730 ζ u (x' + x') ((L : ℤ) • a) / aux_sym_3730 ζ u (x + x') ((L : ℤ) • a)) (fun b => by
      rw [w _ hw, w _ (by simp)]
      obtain ⟨m, hm⟩ := H.aux_lem_276 ((L : ℤ) • (a + b))
      obtain ⟨m', hm'⟩ := H.aux_lem_276 0
      rw [show (L : ℤ) • (a + b) + (2 * L : ℤ) • m = (L : ℤ) • (a + b + (2 : ℤ) • m) by module] at hm
      rw [show (0 : AuxStruct24 g) + (2 * L : ℤ) • m' = (L : ℤ) • ((2 : ℤ) • (a + b + m + m') - a - b - (a + b + (2 : ℤ) • m)) by
        module] at hm'
      have R := sum_lem_212 S x x' a b (a + b + (2 : ℤ) • m) (a + b + m + m')
      have R' := congrArg (fun t => κ ^ 2 * t) (sum_lem_212 S x' x' a b (a + b + (2 : ℤ) • m) (a + b + m + m'))
      simp only [Finset.mul_sum] at R'
      have E := R.trans ((Finset.sum_congr rfl fun m _ => by rw [hx, hx]; ring).trans R'.symm)
      rw [div_mul_eq_mul_div, eq_div_iff ha]
      refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero g h2) (mul_ne_zero hm hm')) ?_
      linear_combination E) i
  simpa only [sub_self, map_zero, sub_zero] using this
end inj

end aux_sym_2832.aux_sym_6397
