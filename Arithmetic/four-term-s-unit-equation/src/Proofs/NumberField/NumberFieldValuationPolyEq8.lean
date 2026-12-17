import Proofs.NumberField.NumberFieldPlaceValuation20
import Proofs.NumberField.NumberFieldPolyFinrank30

noncomputable section

namespace aux_sym_5167.AuxNs2095

open NumberField IsDedekindDomain Height Module aux_sym_5167.aux_sym_6426 aux_sym_5167.aux_sym_6426.Field aux_sym_5167.AuxNs899 aux_sym_5167.AuxNs1900

namespace AuxNs3616

theorem eq_of_ring_hom_lem_140 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (u : Fin 4 → R) :
    f (auxDef_523 u) = auxDef_523 (f ∘ u) := by
  simp only [auxDef_523, aux_sym_3862, Function.comp_apply, map_sub, map_mul, map_add, map_pow, map_ofNat]

theorem aux_eq_lem_9197 {R : Type} [CommRing R] (c : R) (u : Fin 4 → R) :
    auxDef_523 (c • u) = c ^ 8 * auxDef_523 u := by
  simp only [auxDef_523, aux_sym_3862, Pi.smul_apply, smul_eq_mul]
  ring

theorem aux_eq_zero_lem_1428 {F : Type} [Field F] [CharZero F] (j : Fin 3) :
    {r : F | auxDef_523 ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ aux_sym_71 j) = 0}.Finite := by
  let V : Fin 4 → Polynomial F := ![Polynomial.C 2, -1, Polynomial.X, -1 - Polynomial.X]
  let p : Polynomial F := auxDef_523 (V ∘ aux_sym_71 j)
  have aux_sym_398 : ∀ r : F, p.eval r = auxDef_523 ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ aux_sym_71 j) := by
    intro r
    have h := eq_of_ring_hom_lem_140 (Polynomial.evalRingHom r) (V ∘ aux_sym_71 j)
    rw [Polynomial.coe_evalRingHom] at h
    rw [h]
    congr 1
    funext i
    simp only [Function.comp_apply]
    generalize aux_sym_71 j i = k
    fin_cases k <;> simp [V]
  have hp : p ≠ 0 := by
    intro h0
    have h1 := aux_sym_398 1
    rw [h0, Polynomial.eval_zero] at h1
    fin_cases j <;> norm_num [auxDef_523, aux_sym_3862, aux_sym_71, Equiv.swap_apply_def] at h1
  refine (Polynomial.finite_setOfPred_isRoot hp).subset fun r hr => ?_
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, aux_sym_398] at hr ⊢
  exact hr

theorem aux_sym_385 {α : Type} (s : Set α) (hs : s.Finite) (f : α → ℝ) :
    ∃ M : ℝ, ∀ x ∈ s, f x ≤ M := by
  obtain ⟨M, hM⟩ := (hs.image f).bddAbove
  exact ⟨M, fun x hx => hM ⟨x, hx, rfl⟩⟩

theorem aux_le_lem_6667 {F : Type} [Field F] [NumberField F] (a : Fin 4 → F) (i j : Fin 4) :
    logHeight₁ (a i / a j) ≤ logHeight a := by
  rw [logHeight₁_div_eq_logHeight]
  have h : ![a i, a j] = a ∘ ![i, j] := by
    funext k
    fin_cases k <;> rfl
  rw [h]
  exact logHeight_comp_le _ _

theorem of_number_field_lem_72 {F : Type} [Field F] [NumberField F]
    (T : Set (Projectivization F (Fin 4 → F))) (B : ℝ)
    (h : ∀ P ∈ T, ∀ i j, logHeight₁ ((P.rep i / P.rep j) ^ 8) ≤ B) : T.Finite := by
  have hR := NumberField.finite_setOfPred_logHeight₁_le F (B / 8)
  have hI : Set.InjOn (fun P : Projectivization F (Fin 4 → F) => fun i j => P.rep i / P.rep j)
      T := by
    intro P _ Q _ hPQ
    obtain ⟨k, hk⟩ : ∃ k, P.rep k ≠ 0 := by
      by_contra hc
      push Not at hc
      exact P.rep_nonzero (funext hc)
    have e : ∀ i, P.rep i / P.rep k = Q.rep i / Q.rep k := fun i => congrFun (congrFun hPQ i) k
    have hk' : Q.rep k ≠ 0 := by
      intro h0
      have h1 := e k
      rw [div_self hk, h0, div_zero] at h1
      exact one_ne_zero h1
    rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨P.rep k / Q.rep k, funext fun i => ?_⟩
    have h1 := e i
    rw [div_eq_div_iff hk hk'] at h1
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_eq_iff hk']
    linear_combination -h1
  have hfin : (Set.pi Set.univ fun _ : Fin 4 => Set.pi Set.univ fun _ : Fin 4 =>
      {x : F | logHeight₁ x ≤ B / 8}).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => hR
  refine Set.Finite.of_finite_image (hfin.subset ?_) hI
  rintro _ ⟨P, hP, rfl⟩
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, forall_const]
  intro i j
  have h1 := h P hP i j
  rw [logHeight₁_pow] at h1
  push_cast at h1
  linarith


def AuxNs13 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (w : F) : Prop :=
  ∃ n : ℤ, v.valuation F w = WithZero.exp (8 * n)

def numberFieldDef_159 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (w : F) :
    Prop :=
  ∀ v ∉ S, w = 0 ∨ AuxNs13 v w

theorem of_number_field_lem_28 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (hx : x ≠ 0) : AuxNs13 v (x ^ 8) := by
  obtain ⟨k, hk⟩ := aux_sym_5167.aux_sym_6426.Field.aux_sym_9806.exp_eq_of_number_field_lem_3 v hx
  refine ⟨k, ?_⟩
  rw [map_pow, hk, ← WithZero.exp_nsmul, nsmul_eq_mul]
  norm_cast

theorem of_number_field_lem_62 {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {w : F}
    (h : AuxNs13 v w) : AuxNs13 v (-w) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [Valuation.map_neg, hn]⟩

theorem of_number_field_lem_65 {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {w w' : F}
    (h : AuxNs13 v w) (h' : AuxNs13 v w') : AuxNs13 v (w / w') := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := h'
  refine ⟨n - m, ?_⟩
  rw [map_div₀, hn, hm, ← WithZero.exp_sub]
  congr 1
  ring

theorem of_number_field_lem_35 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (x : F) :
    numberFieldDef_159 S (x ^ 8) := by
  intro v _
  by_cases hx : x = 0
  · left
    rw [hx]
    ring
  · exact Or.inr (of_number_field_lem_28 v hx)

theorem of_number_field_lem_91 {F : Type} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))} {w : F}
    (h : numberFieldDef_159 S w) : numberFieldDef_159 S (-w) := by
  intro v aux_sym_6589
  rcases h v aux_sym_6589 with h0 | h0
  · left
    rw [h0, neg_zero]
  · exact Or.inr (of_number_field_lem_62 h0)

theorem of_number_field_lem_34 {F : Type} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (h2 : ∀ v ∉ S, v.valuation F 2 = 1) {w : F} (h : numberFieldDef_159 S w) : numberFieldDef_159 S (2 * w) := by
  intro v aux_sym_6589
  rcases h v aux_sym_6589 with h0 | ⟨n, hn⟩
  · left
    rw [h0, mul_zero]
  · exact Or.inr ⟨n, by rw [map_mul, h2 v aux_sym_6589, one_mul, hn]⟩

theorem aux_sym_3819 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (a : Fin 4 → F) (h : ∀ i, numberFieldDef_159 S (a i)) : aux_sym_142 S a := by
  intro v aux_sym_6589 k hk i
  rw [map_div₀]
  rcases h i v aux_sym_6589 with h0 | ⟨n, hn⟩
  · right
    rw [h0, map_zero, zero_div]
    exact zero_le
  rcases h k v aux_sym_6589 with h0 | ⟨m, hm⟩
  · right
    rw [h0, map_zero, div_zero]
    exact zero_le
  have hle := hk i
  rw [hn, hm, WithZero.exp_le_exp] at hle
  rw [hn, hm, ← WithZero.exp_sub]
  rcases eq_or_lt_of_le hle with he | hlt
  · left
    rw [he, sub_self, WithZero.exp_zero]
  · right
    rw [WithZero.exp_le_exp]
    omega

theorem of_number_field_exp_lem_2 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (aux_sym_6589 : v.valuation F 2 = WithZero.exp (-1 : ℤ)) (g q : F) (hg : g ≠ 0) (hq : AuxNs13 v q)
    (h : g ^ 2 = -32 * q) : False := by
  obtain ⟨m, hm⟩ := aux_sym_5167.aux_sym_6426.Field.aux_sym_9806.exp_eq_of_number_field_lem_3 v hg
  obtain ⟨n, hn⟩ := hq
  have h32 : (-32 : F) = -(2 ^ 5) := by norm_num
  have h1 := congrArg (fun w => v.valuation F w) h
  rw [map_pow, map_mul, h32, Valuation.map_neg, map_pow, aux_sym_6589, hm, hn, ← WithZero.exp_nsmul,
    ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_inj] at h1
  simp only [nsmul_eq_mul] at h1
  push_cast at h1
  omega

theorem aux_sym_843 {F : Type} [Field F] [NumberField F] (b c d : F) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (B : ℝ) (hB : 0 ≤ B) (h1 : logHeight₁ (c / b) ≤ B) (h2 : logHeight₁ (d / b) ≤ B) (x y : F)
    (hx : x = b ∨ x = c ∨ x = d) (hy : y = b ∨ y = c ∨ y = d) : logHeight₁ (x / y) ≤ 2 * B := by
  have hinv : ∀ s t : F, logHeight₁ (s / t) = logHeight₁ (t / s) := fun s t => by
    rw [← inv_div, logHeight₁_inv]
  have hcd : logHeight₁ (c / d) ≤ 2 * B := by
    have e : c / d = (c / b) * (d / b)⁻¹ := by field_simp
    rw [e]
    have := logHeight₁_mul_le (c / b) (d / b)⁻¹
    rw [logHeight₁_inv] at this
    linarith
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals first
    | (rw [div_self (by assumption), logHeight₁_one]; linarith)
    | linarith
    | (rw [hinv]; linarith)


theorem aux_sym_2634 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (h2 : ∀ v ∉ S, v.valuation F 2 = 1) (B : ℝ)
    (hA : ∀ a : Fin 4 → F, auxDef_210 a → aux_sym_142 S a → auxDef_13978 a ∨ logHeight a ≤ B)
    (hR : ∀ r : F, (r = 1 ∨ r = -2 ∨
      ∃ j, auxDef_523 ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ aux_sym_71 j) = 0) →
      logHeight₁ r ≤ B ∧ logHeight₁ (-1 - r) ≤ B)
    (b c d : F) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hs : b + c + d = 0) (h_step_28791 : b + c ≠ 0)
    (h_step_21504 : b + d ≠ 0) (aux_sym_9191 : numberFieldDef_159 S b) (aux_sym_1733 : numberFieldDef_159 S c) (wd : numberFieldDef_159 S d) :
    logHeight₁ (c / b) ≤ B ∧ logHeight₁ (d / b) ≤ B := by
  have hdb : d / b = -1 - c / b := by
    field_simp
    linear_combination hs
  rw [hdb]
  by_cases hq : c = -2 * b ∨ c = b ∨ d = -2 * b ∨ d = b
  · apply hR
    rcases hq with h | h | h | h
    · right; left
      rw [h]
      field_simp
    · left
      rw [h, div_self hb]
    · left
      have e : c = b := by linear_combination hs - h
      rw [e, div_self hb]
    · right; left
      have e : c = -2 * b := by linear_combination hs - h
      rw [e]
      field_simp
  push Not at hq
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620⟩ := hq
  let a : Fin 4 → F := ![2 * b, -b, c, d]
  have hP : auxDef_210 a := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.sum_univ_four]
      show 2 * b + -b + c + d = 0
      linear_combination hs
    · intro i
      fin_cases i
      exacts [mul_ne_zero two_ne_zero hb, neg_ne_zero.2 hb, hc, hd]
    · intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | exact absurd rfl hij
        | (intro h
           simp [a] at h
           first
             | exact hb (by linear_combination h)
             | exact aux_sym_1323 (by linear_combination h)
             | exact aux_sym_1492 (by linear_combination h)
             | exact aux_sym_4257 (by linear_combination h)
             | exact aux_sym_9620 (by linear_combination h)
             | exact hb (by linear_combination -h)
             | exact aux_sym_1323 (by linear_combination -h)
             | exact aux_sym_1492 (by linear_combination -h)
             | exact aux_sym_4257 (by linear_combination -h)
             | exact aux_sym_9620 (by linear_combination -h)
             | exact hb (by linear_combination hs - h)
)
  have hF : aux_sym_142 S a := by
    refine aux_sym_3819 S a fun i => ?_
    fin_cases i
    exacts [of_number_field_lem_34 h2 aux_sym_9191, of_number_field_lem_91 aux_sym_9191, aux_sym_1733, wd]
  rcases hA a hP hF with ⟨j, hj⟩ | hh
  · apply hR
    right; right
    refine ⟨j, ?_⟩
    let V : Fin 4 → F := ![2, -1, c / b, -1 - c / b]
    have hav : a = b • V := by
      funext i
      fin_cases i
      · show 2 * b = b * 2
        ring
      · show -b = b * -1
        ring
      · show c = b * (c / b)
        field_simp
      · show d = b * (-1 - c / b)
        field_simp
        linear_combination hs
    rw [hav] at hj
    have e : auxDef_523 ((b • V) ∘ aux_sym_71 j) = b ^ 8 * auxDef_523 (V ∘ aux_sym_71 j) :=
      aux_eq_lem_9197 b (V ∘ aux_sym_71 j)
    rw [e] at hj
    exact (mul_eq_zero.1 hj).resolve_left (pow_ne_zero 8 hb)
  · rw [← hdb]
    have e1 : logHeight₁ (c / b) = logHeight₁ (a 2 / a 1) := by
      show _ = logHeight₁ (c / -b)
      rw [div_neg, logHeight₁_neg]
    have e2 : logHeight₁ (d / b) = logHeight₁ (a 3 / a 1) := by
      show _ = logHeight₁ (d / -b)
      rw [div_neg, logHeight₁_neg]
    rw [e1, e2]
    exact ⟨(aux_le_lem_6667 a 2 1).trans hh, (aux_le_lem_6667 a 3 1).trans hh⟩

theorem aux_lem_29504 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (h2 : ∀ v ∉ S, v.valuation F 2 = 1) (B : ℝ) (hB : 0 ≤ B)
    (hA : ∀ a : Fin 4 → F, auxDef_210 a → aux_sym_142 S a → auxDef_13978 a ∨ logHeight a ≤ B)
    (hR : ∀ r : F, (r = 1 ∨ r = -2 ∨
      ∃ j, auxDef_523 ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ aux_sym_71 j) = 0) →
      logHeight₁ r ≤ B ∧ logHeight₁ (-1 - r) ≤ B)
    (a : Fin 4 → F) (z : Fin 4) (hz : a z = 0) (hs : ∑ i, a i = 0)
    (hp : ∀ i j, i ≠ j → a i + a j ≠ 0) (hw : ∀ i, numberFieldDef_159 S (a i)) :
    ∀ i j, logHeight₁ (a i / a j) ≤ 2 * B := by
  have aux_sym_8036 : ∀ k, k ≠ z → a k ≠ 0 := fun k hk h => hp z k (Ne.symm hk) (by rw [hz, h, add_zero])
  rw [Fin.sum_univ_four] at hs
  have key : ∀ b c d : Fin 4, b ≠ z → c ≠ z → d ≠ z → a b + a c + a d = 0 → b ≠ c → b ≠ d →
      ∀ i j, (i = z ∨ i = b ∨ i = c ∨ i = d) → (j = z ∨ j = b ∨ j = c ∨ j = d) →
      logHeight₁ (a i / a j) ≤ 2 * B := by
    intro b c d hb hc hd h_step_49251 hbc aux_sym_7917 i j hi hj
    obtain ⟨h1, h_step_48525⟩ := aux_sym_2634 S h2 B hA hR (a b) (a c) (a d) (aux_sym_8036 b hb) (aux_sym_8036 c hc) (aux_sym_8036 d hd) h_step_49251
      (hp b c hbc) (hp b d aux_sym_7917) (hw b) (hw c) (hw d)
    rcases hi with rfl | hi
    · rw [hz, zero_div, logHeight₁_zero]
      linarith
    rcases hj with rfl | hj
    · rw [hz, div_zero, logHeight₁_zero]
      linarith
    exact aux_sym_843 (a b) (a c) (a d) (aux_sym_8036 b hb) (aux_sym_8036 c hc) (aux_sym_8036 d hd) B hB h1 h_step_48525 (a i) (a j)
      (by rcases hi with rfl | rfl | rfl <;> simp) (by rcases hj with rfl | rfl | rfl <;> simp)
  have h4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  intro i j
  obtain rfl | rfl | rfl | rfl := h4 z
  · exact key 1 2 3 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)
  · exact key 0 2 3 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)
  · exact key 0 1 3 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)
  · exact key 0 1 2 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)

theorem sum_eq_zero_of_number_field_exp_lem {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (aux_sym_6589 : v.valuation F 2 = WithZero.exp (-1 : ℤ)) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (hE : ∀ i, AuxNs13 v (a i)) (hs : ∑ i, a i = 0) (j : Fin 3) (hj : auxDef_523 (a ∘ aux_sym_71 j) = 0) :
    ∃ u : Fin 4 → F, (u 3 = -32 ∧ ∑ i, u i = 0 ∧ auxDef_523 u = 0 ∧ u ∉ aux_sym_187 '' aux_sym_7777 F) ∧
      ∀ i k, a i / a k = u (aux_sym_71 j i) / u (aux_sym_71 j k) := by
  have hσ : ∀ i, aux_sym_71 j (aux_sym_71 j i) = i := fun i => Equiv.swap_apply_self _ _ _
  set σ := aux_sym_71 j
  set c : F := -32 / a (σ 3) with h_step_47321
  have hc : c ≠ 0 := div_ne_zero (by norm_num) (ha _)
  have hu : ∀ i, (c • (a ∘ σ)) i = c * a (σ i) := fun i => rfl
  refine ⟨c • (a ∘ σ), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hu, h_step_47321]
    field_simp [ha (σ 3)]
  · simp only [hu, ← Finset.mul_sum]
    rw [Equiv.sum_comp σ a, hs, mul_zero]
  · rw [aux_eq_lem_9197, hj, mul_zero]
  · rintro ⟨P, -, hP⟩
    have h0 := congrFun hP 0
    have h3 := congrFun hP 3
    rw [hu] at h0 h3
    simp [aux_sym_187] at h0 h3
    have hg : (P.1 ^ 2 + 3 - 2 * P.2) ^ 2 = -32 * (a (σ 0) / a (σ 3)) := by
      rw [h0, h_step_47321]
      ring
    refine of_number_field_exp_lem_2 v aux_sym_6589 (P.1 ^ 2 + 3 - 2 * P.2) (a (σ 0) / a (σ 3)) ?_ (of_number_field_lem_65 (hE _) (hE _)) hg
    intro h
    apply mul_ne_zero hc (ha (σ 0))
    rw [← h0, h]
    ring
  · intro i k
    rw [hu, hu, hσ, hσ, mul_div_mul_left _ _ hc]


theorem of_number_field_lem_42 {F : Type} [Field F] [NumberField F] (x : Fin 4 → F) (i j : Fin 4) :
    logHeight₁ ((x i / x j) ^ 8) =
      logHeight₁ ((![x 0 ^ 8, x 1 ^ 8, -x 2 ^ 8, -x 3 ^ 8] : Fin 4 → F) i /
        (![x 0 ^ 8, x 1 ^ 8, -x 2 ^ 8, -x 3 ^ 8] : Fin 4 → F) j) := by
  rw [div_pow]
  fin_cases i <;> fin_cases j <;> simp [neg_div, div_neg, logHeight₁_neg]

theorem aux_decl_21 : auxDef_8389 := by
  intro h_step_48012 h_step_8254 F _ _ aux_sym_6589
  obtain ⟨v0, aux_sym_10642⟩ := aux_sym_6589
  set S : Set (HeightOneSpectrum (𝓞 F)) := {v | v.valuation F 2 ≠ 1} with h_step_38171
  have hS : S.Finite := aux_sym_5167.aux_sym_6426.Field.aux_sym_9806.ne_of_number_field_lem_2 (2 : F) two_ne_zero
  have h2 : ∀ v ∉ S, v.valuation F 2 = 1 := fun v aux_sym_6589 => by simpa [h_step_38171] using aux_sym_6589
  obtain ⟨aux_sym_10729, hA⟩ : ∃ aux_sym_10729 : ℝ, ∀ a : Fin 4 → F, auxDef_210 a → aux_sym_142 S a →
      auxDef_13978 a ∨ logHeight a ≤ aux_sym_10729 :=
    ⟨_, fun a hp hf => h_step_48012 F S hS a hp hf⟩
  have h_step_12338 : ∀ (u : Fin 4 → F) (i k : Fin 4),
      logHeight₁ (u i / u k) ≤ ∑ i', ∑ k', logHeight₁ (u i' / u k') := by
    intro u i k
    calc logHeight₁ (u i / u k) ≤ ∑ k', logHeight₁ (u i / u k') :=
          Finset.single_le_sum (f := fun k' => logHeight₁ (u i / u k'))
            (fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ k)
      _ ≤ _ := Finset.single_le_sum (f := fun i' => ∑ k', logHeight₁ (u i' / u k'))
            (fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ i)
  obtain ⟨aux_sym_7296, aux_sym_4104⟩ := aux_sym_385 _ (h_step_8254 F) fun u => ∑ i', ∑ k', logHeight₁ (u i' / u k')
  have h_step_20973 : {r : F | r = 1 ∨ r = -2 ∨
      ∃ j, auxDef_523 ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ aux_sym_71 j) = 0}.Finite := by
    refine ((Set.finite_singleton (1 : F)).union ((Set.finite_singleton (-2 : F)).union
      (Set.finite_iUnion fun j => aux_eq_zero_lem_1428 (F := F) j))).subset ?_
    rintro r (h | h | ⟨j, hj⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Set.mem_iUnion.2 ⟨j, hj⟩))
  obtain ⟨aux_sym_1455, aux_sym_8842⟩ := aux_sym_385 _ h_step_20973 fun r => logHeight₁ r + logHeight₁ (-1 - r)
  set B := |aux_sym_10729| + |aux_sym_7296| + |aux_sym_1455| with h_step_18648
  have hB0 : 0 ≤ B := by positivity
  have hA' : ∀ a : Fin 4 → F, auxDef_210 a → aux_sym_142 S a → auxDef_13978 a ∨ logHeight a ≤ B := by
    intro a hp hf
    rcases hA a hp hf with h | h
    · exact Or.inl h
    · right
      have := le_abs_self aux_sym_10729
      have := abs_nonneg aux_sym_7296
      have := abs_nonneg aux_sym_1455
      linarith
  have hR' : ∀ r : F, (r = 1 ∨ r = -2 ∨
      ∃ j, auxDef_523 ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ aux_sym_71 j) = 0) →
      logHeight₁ r ≤ B ∧ logHeight₁ (-1 - r) ≤ B := by
    intro r hr
    have h := aux_sym_8842 r hr
    have := zero_le_logHeight₁ r
    have := zero_le_logHeight₁ (-1 - r)
    have := le_abs_self aux_sym_1455
    have := abs_nonneg aux_sym_10729
    have := abs_nonneg aux_sym_7296
    constructor <;> linarith
  apply of_number_field_lem_72 _ (2 * B)
  rintro P ⟨heq, aux_sym_8036, h_step_32407, h_step_12017⟩ i j
  rw [of_number_field_lem_42]
  set x := P.rep
  set a : Fin 4 → F := ![x 0 ^ 8, x 1 ^ 8, -x 2 ^ 8, -x 3 ^ 8] with h_step_39045
  have hsum : ∑ i, a i = 0 := by
    rw [Fin.sum_univ_four]
    show x 0 ^ 8 + x 1 ^ 8 + -x 2 ^ 8 + -x 3 ^ 8 = 0
    linear_combination heq
  have h_step_16059 : ∀ i j, i ≠ j → a i + a j ≠ 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | (intro h
         simp [a] at h
         first
           | exact aux_sym_8036 (by linear_combination h)
           | exact aux_sym_8036 (by linear_combination -h)
           | exact h_step_32407 (by linear_combination h)
           | exact h_step_32407 (by linear_combination -h)
           | exact h_step_12017 (by linear_combination h)
           | exact h_step_12017 (by linear_combination -h)
           | exact aux_sym_8036 (by linear_combination h + heq)
           | exact aux_sym_8036 (by linear_combination -h + heq)
           | exact aux_sym_8036 (by linear_combination h - heq)
           | exact aux_sym_8036 (by linear_combination -h - heq)
           | exact h_step_32407 (by linear_combination h + heq)
           | exact h_step_32407 (by linear_combination -h + heq)
           | exact h_step_32407 (by linear_combination h - heq)
           | exact h_step_32407 (by linear_combination -h - heq)
           | exact h_step_12017 (by linear_combination h + heq)
           | exact h_step_12017 (by linear_combination -h + heq)
)
  have aux_sym_5406 : ∀ i, numberFieldDef_159 S (a i) := by
    intro i
    fin_cases i
    exacts [of_number_field_lem_35 S _, of_number_field_lem_35 S _, of_number_field_lem_91 (of_number_field_lem_35 S _),
      of_number_field_lem_91 (of_number_field_lem_35 S _)]
  revert i j
  by_cases hz : ∃ z, a z = 0
  · obtain ⟨z, hz⟩ := hz
    exact aux_lem_29504 S h2 B hB0 hA' hR' a z hz hsum h_step_16059 aux_sym_5406
  push Not at hz
  have e0 : ∀ i, a i = 0 ↔ x i = 0 := by
    intro i
    fin_cases i <;> simp [a]
  have hx : ∀ i, x i ≠ 0 := fun i h => hz i ((e0 i).2 h)
  have hE : ∀ i, AuxNs13 v0 (a i) := by
    intro i
    fin_cases i
    exacts [of_number_field_lem_28 v0 (hx 0), of_number_field_lem_28 v0 (hx 1), of_number_field_lem_62 (of_number_field_lem_28 v0 (hx 2)),
      of_number_field_lem_62 (of_number_field_lem_28 v0 (hx 3))]
  intro i j
  rcases hA' a ⟨hsum, hz, h_step_16059⟩ (aux_sym_3819 S a aux_sym_5406) with ⟨aux_sym_4775, h_step_34372⟩ | hh
  · obtain ⟨u, hu, aux_sym_8683⟩ := sum_eq_zero_of_number_field_exp_lem v0 aux_sym_10642 a hz hE hsum aux_sym_4775 h_step_34372
    rw [aux_sym_8683]
    have h1 := (h_step_12338 u (aux_sym_71 aux_sym_4775 i) (aux_sym_71 aux_sym_4775 j)).trans (aux_sym_4104 u hu)
    have := le_abs_self aux_sym_7296
    have := abs_nonneg aux_sym_10729
    have := abs_nonneg aux_sym_1455
    linarith
  · have := aux_le_lem_6667 a i j
    linarith

end AuxNs3616

theorem AuxNs3616 : auxDef_8389 := by
  exact AuxNs3616.aux_decl_21

end aux_sym_5167.AuxNs2095
