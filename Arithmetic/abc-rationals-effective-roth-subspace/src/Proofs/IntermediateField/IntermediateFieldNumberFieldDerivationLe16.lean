import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs13

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module WithZero aux_sym_5167.D

variable {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω]

private lemma alg_hom_le_lem_24 (v : aux_sym_9762 Ω) (a : aux_sym_4014) : v.1 (algebraMap aux_sym_4014 Ω a) ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (v.2.2 a ha).le

private lemma aux_le_lem_6550 (v : aux_sym_9762 Ω) (z : ℤ) : v.1 (z : Ω) ≤ 1 := by
  simpa using alg_hom_le_lem_24 v (z : aux_sym_4014)

private lemma aux_eq_lem_60 (v : aux_sym_9762 Ω) {z : ℤ} (hz : z ≠ 0) : v.1 (z : Ω) = 1 := by
  simpa using v.2.2 (z : aux_sym_4014) (by exact_mod_cast hz)

private lemma aeval_le_lem_5 (v : aux_sym_9762 Ω) {x : Ω} (hx : v.1 x ≤ 1) (P : aux_sym_4014[X]) :
    v.1 (aeval x P) ≤ 1 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact v.1.map_add_le hp hq
  | monomial n a =>
    rw [aeval_monomial, map_mul, map_pow]
    calc v.1 (algebraMap aux_sym_4014 Ω a) * v.1 x ^ n ≤ 1 * 1 ^ n := by gcongr; exact alg_hom_le_lem_24 v a
      _ = 1 := by simp

private lemma exp_log_eq_lem_15 (v : aux_sym_9762 Ω) {u : Ω} (hu : u ≠ 0) : v.1 u = exp (-(-log (v.1 u))) := by
  rw [neg_neg, exp_log (by simpa using hu)]

private lemma lt_of_exp_lem_3 {a x : ℤᵐ⁰} {e : ℕ} (he : 0 < e) (ha : a ≤ exp (-e : ℤ))
    (hx : x ≠ 0) : a * x < x := by
  calc a * x ≤ exp (-e : ℤ) * x := by gcongr
    _ = exp (-e + log x) := by rw [exp_add, exp_log hx]
    _ < exp (log x) := by rw [exp_lt_exp]; omega
    _ = x := exp_log hx

private lemma exp_le_lem_110 {x : ℤᵐ⁰} {n : ℤ} (h : x < exp n) : x ≤ exp (n - 1) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [← exp_log hx] at h ⊢
    rw [exp_lt_exp] at h
    rw [exp_le_exp]; omega

private lemma aux_lem_16897 (v : aux_sym_9762 Ω) {e : ℕ} (he : 0 < e) (x : Ω) : v.1 ((e : Ω) * x) =
    v.1 x := by
  have h : v.1 (e : Ω) = 1 := by simpa using aux_eq_lem_60 v (z := e) (by exact_mod_cast he.ne')
  rw [map_mul, h, one_mul]

private lemma aux_sym_216 (hL : auxDef_9075) (C : AuxStruct209 Ω) (v : aux_sym_9762 Ω) {b : aux_sym_4014} {e : ℕ}
    (aux_sym_6589 : C.Over v b e)
    {ρ r : Ω} (hρ : ρ = (C.t - algebraMap aux_sym_4014 Ω b) * r) (hr : v.1 r = 1) (hdr : v.1 (C.d r) ≤ 1)
    (E I : ℕ) (j : ℤ) {u : Ω} (hu : v.1 u = exp (-j)) :
    ∃ err : Ω, v.1 err < v.1 u ∧
      (e : Ω) * (E * ρ * C.d u + I * C.d ρ * u) = ((E * j + e * I : ℤ) : Ω) * r * u + err := by
  have hu0 : v.1 u ≠ 0 := by rw [hu]; exact exp_ne_zero
  have aux_sym_5417 := hL Ω C v b e j u aux_sym_6589 hu
  set τ := C.t - algebraMap aux_sym_4014 Ω b with hτ
  have h_step_12533 : C.d τ = 1 := by simp [hτ, C.fld_1546]
  have h_step_37884 : C.d ρ = τ * C.d r + r := by
    rw [hρ, Derivation.leibniz, h_step_12533, smul_eq_mul, smul_eq_mul, mul_one]
  refine ⟨r * ((E : ℤ) * ((e : Ω) * τ * C.d u - j * u)) + ((e * I : ℤ) : Ω) * τ * C.d r * u, ?_, ?_⟩
  · apply v.1.map_add_lt
    · rw [map_mul, map_mul, hr, one_mul]
      calc v.1 ((E : ℤ) : Ω) * v.1 ((e : Ω) * τ * C.d u - j * u) ≤
            1 * v.1 ((e : Ω) * τ * C.d u - j * u) := by
            gcongr; exact aux_le_lem_6550 v _
        _ < v.1 u := by rw [one_mul]; exact aux_sym_5417
    · rw [map_mul, map_mul, map_mul]
      apply lt_of_exp_lem_3 aux_sym_6589.1 _ hu0
      calc v.1 ((e * I : ℤ) : Ω) * v.1 τ * v.1 (C.d r) ≤ 1 * exp (-e : ℤ) * 1 := by
            gcongr
            · exact aux_le_lem_6550 v _
            · exact aux_sym_6589.2.le
        _ = exp (-e : ℤ) := by simp
  · rw [h_step_37884, hρ]
    push_cast
    ring

private lemma aux_lem_13978 (hL : auxDef_9075) (C : AuxStruct209 Ω) (v : aux_sym_9762 Ω) {b : aux_sym_4014} {e : ℕ}
    (aux_sym_6589 : C.Over v b e)
    {ρ r : Ω} (hρ : ρ = (C.t - algebraMap aux_sym_4014 Ω b) * r) (hr : v.1 r = 1) (hdr : v.1 (C.d r) ≤ 1)
    (E I : ℕ) (u : Ω) : v.1 (E * ρ * C.d u + I * C.d ρ * u) ≤ v.1 u := by
  by_cases hu : u = 0
  · simp [hu]
  obtain ⟨err, h_step_1806, heq⟩ := aux_sym_216 hL C v aux_sym_6589 hρ hr hdr E I _ (exp_log_eq_lem_15 v hu)
  rw [← aux_lem_16897 v aux_sym_6589.1, heq]
  apply v.1.map_add_le _ h_step_1806.le
  rw [map_mul, map_mul, hr, mul_one]
  calc v.1 _ * v.1 u ≤ 1 * v.1 u := by
        gcongr; simpa using aux_le_lem_6550 v (E * -log (v.1 u) + e * I)
    _ = v.1 u := one_mul _

private lemma lt_of_alg_hom_exp_lem (hL : auxDef_9075) (C : AuxStruct209 Ω) (v : aux_sym_9762 Ω) {b : aux_sym_4014} {e : ℕ}
    (aux_sym_6589 : C.Over v b e)
    {ρ r : Ω} (hρ : ρ = (C.t - algebraMap aux_sym_4014 Ω b) * r) (hr : v.1 r = 1) (hdr : v.1 (C.d r) ≤ 1)
    (I : ℕ) (u : Ω) (hu : v.1 u = exp (I : ℤ)) : v.1 (e * ρ * C.d u + I * C.d ρ * u) < v.1 u := by
  obtain ⟨err, h_step_1806, heq⟩ := aux_sym_216 hL C v aux_sym_6589 hρ hr hdr e I (-I) (by rw [neg_neg]; exact hu)
  have h0 : ((e : ℤ) * -(I : ℤ) + e * I : ℤ) = 0 := by ring
  rw [h0, Int.cast_zero, zero_mul, zero_mul, zero_add] at heq
  rw [← aux_lem_16897 v aux_sym_6589.1, heq]
  exact h_step_1806

private lemma aux_lem_115 (hL : auxDef_9075) (C : AuxStruct209 Ω) (v : aux_sym_9762 Ω) {b : aux_sym_4014} {e : ℕ}
    (aux_sym_6589 : C.Over v b e)
    {ρ r : Ω} (hρ : ρ = (C.t - algebraMap aux_sym_4014 Ω b) * r) (hr : v.1 r = 1) (hdr : v.1 (C.d r) ≤ 1)
    (E I : ℕ) (hI : 0 < I) (u : Ω) (hu1 : v.1 u ≤ 1) : v.1 (E * ρ * C.d u + I * C.d ρ * u) =
        v.1 u := by
  by_cases hu : u = 0
  · simp [hu]
  obtain ⟨err, h_step_1806, heq⟩ := aux_sym_216 hL C v aux_sym_6589 hρ hr hdr E I _ (exp_log_eq_lem_15 v hu)
  have hj : 0 ≤ -log (v.1 u) := by
    have h : exp (log (v.1 u)) ≤ exp 0 := by
      rw [exp_log (show v.1 u ≠ 0 by simpa using hu), exp_zero]; exact hu1
    rw [exp_le_exp] at h; omega
  have hc : (E * -log (v.1 u) + e * I : ℤ) ≠ 0 := by
    have : (0 : ℤ) < e * I := by have := aux_sym_6589.1; positivity
    have : (0 : ℤ) ≤ E * -log (v.1 u) := by positivity
    omega
  have h_step_7688 : v.1 (((E * -log (v.1 u) + e * I : ℤ) : Ω) * r * u) = v.1 u := by
    rw [map_mul, map_mul, hr, aux_eq_lem_60 v hc, one_mul, one_mul]
  rw [← aux_lem_16897 v aux_sym_6589.1, heq, v.1.map_add_eq_of_lt_left (by rw [h_step_7688]; exact h_step_1806), h_step_7688]

private lemma le_of_list_lem_18 {α : Type} (v : aux_sym_9762 Ω) (f : Ω → α → Ω) (L : List α)
    (hf : ∀ p ∈ L, ∀ u, v.1 (f u p) ≤ v.1 u) (w : Ω) : v.1 (L.foldl f w) ≤ v.1 w := by
  induction L generalizing w with
  | nil => simp
  | cons p L ih =>
    rw [List.foldl_cons]
    exact (ih (fun q hq => hf q (List.mem_cons_of_mem _ hq)) _).trans (hf p (by simp) _)

private lemma eq_of_list_lem_46 {α : Type} (v : aux_sym_9762 Ω) (f : Ω → α → Ω) (L : List α)
    (hf : ∀ p ∈ L, ∀ u, v.1 u ≤ 1 → v.1 (f u p) = v.1 u) (w : Ω) (hw : v.1 w ≤ 1) :
    v.1 (L.foldl f w) = v.1 w := by
  induction L generalizing w with
  | nil => simp
  | cons p L ih =>
    have h := hf p (by simp) w hw
    rw [List.foldl_cons, ih (fun q hq => hf q (List.mem_cons_of_mem _ hq)) _ (h ▸ hw), h]

private lemma list_le_of_exp_lem (v : aux_sym_9762 Ω) (f : Ω → ℕ × ℕ → Ω) (E : ℕ)
    (hf : ∀ (I : ℕ) u, 0 < I → v.1 u ≤ exp (I : ℤ) → v.1 (f u (E, I)) ≤ exp ((I : ℤ) - 1))
    (M : ℕ) (u : Ω) (h : v.1 u ≤ exp (M : ℤ)) :
    v.1 (((List.range M).map fun i => (E, M - i)).foldl f u) ≤ 1 := by
  induction M generalizing u with
  | zero => simpa using h
  | succ M ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.foldl_cons]
    have hc : ((fun i => (E, M + 1 - i)) ∘ Nat.succ) = fun i => (E, M - i) := by
      funext i; simp [Function.comp, Nat.add_sub_add_right]
    rw [hc]
    apply ih
    simpa using hf (M + 1) u (by omega) (by exact_mod_cast h)

theorem aux_lem_18545 : auxDef_4660 := by
  intro hL Ω _ _ C v b e N M R w aux_sym_6589 heN hR hR'
  obtain ⟨R₁, rfl⟩ : ∃ R₁, R = (X - Polynomial.C b) * R₁ :=
    ⟨_, (mul_divByMonic_eq_iff_isRoot.2 hR).symm⟩
  have hR₁ : R₁.eval b ≠ 0 := by simpa [derivative_mul] using hR'
  set τ := C.t - algebraMap aux_sym_4014 Ω b with hτ
  have h_step_28715 : v.1 τ < 1 := by
    rw [aux_sym_6589.2, ← exp_zero, exp_lt_exp]; have := aux_sym_6589.1; omega
  have ht : v.1 C.t ≤ 1 := by
    have : C.t = τ + algebraMap aux_sym_4014 Ω b := by simp [hτ]
    rw [this]; exact v.1.map_add_le h_step_28715.le (alg_hom_le_lem_24 v b)
  have hρ : aeval C.t ((X - Polynomial.C b) * R₁) = τ * aeval C.t R₁ := by simp [hτ]
  have hr : v.1 (aeval C.t R₁) = 1 := by
    obtain ⟨Q, hQ⟩ : ∃ Q, R₁ - Polynomial.C (R₁.eval b) = (X - Polynomial.C b) * Q :=
      ⟨_, (mul_divByMonic_eq_iff_isRoot.2 (by simp)).symm⟩
    have h1 : aeval C.t R₁ = algebraMap aux_sym_4014 Ω (R₁.eval b) + τ * aeval C.t Q := by
      have := congrArg (aeval C.t) hQ
      simp only [map_sub, map_mul, aeval_C, aeval_X] at this
      rw [← hτ] at this
      rw [← this]; ring
    rw [h1, v.1.map_add_eq_of_lt_left, v.2.2 _ hR₁]
    rw [v.2.2 _ hR₁, map_mul]
    calc v.1 τ * v.1 (aeval C.t Q) ≤ v.1 τ * 1 := by gcongr; exact aeval_le_lem_5 v ht Q
      _ < 1 := by rw [mul_one]; exact h_step_28715
  have hdr : v.1 (C.d (aeval C.t R₁)) ≤ 1 := by
    rw [Derivation.map_aeval, C.fld_1546, smul_eq_mul, mul_one]
    exact aeval_le_lem_5 v ht _
  unfold AuxStruct209.aux_decl_178
  rw [hρ]
  constructor
  · intro hw
    obtain ⟨A, B, hAB⟩ := List.mem_iff_append.1
        (List.mem_range.2 (show e - 1 < N by have := aux_sym_6589.1; omega))
    rw [hAB, List.flatMap_append, List.flatMap_cons, List.foldl_append, List.foldl_append]
    refine (le_of_list_lem_18 v _ _ (fun (p : ℕ × ℕ) _ u => aux_lem_13978 hL C v aux_sym_6589 rfl hr hdr p.1 p.2 u)
        _).trans ?_
    apply list_le_of_exp_lem v _ _ _ M _ ((le_of_list_lem_18 v _ _
        (fun (p : ℕ × ℕ) _ u => aux_lem_13978 hL C v aux_sym_6589 rfl hr hdr p.1 p.2 u) _).trans hw)
    intro I u hI hu
    rw [show e - 1 + 1 = e by have := aux_sym_6589.1; omega]
    rcases hu.lt_or_eq with hlt | heq
    · exact (aux_lem_13978 hL C v aux_sym_6589 rfl hr hdr e I u).trans (exp_le_lem_110 hlt)
    · exact exp_le_lem_110 ((lt_of_alg_hom_exp_lem hL C v aux_sym_6589 rfl hr hdr I u heq).trans_eq heq)
  · intro hw
    apply eq_of_list_lem_46 v _ _ _ w hw
    intro p hp u hu
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨a, -, i, hi, rfl⟩ := hp
    exact aux_lem_115 hL C v aux_sym_6589 rfl hr hdr _ _ (by simp; omega) u hu

end aux_sym_4781.AuxNs4211
