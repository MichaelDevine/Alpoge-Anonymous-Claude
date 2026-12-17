import Proofs.Computability.Computable6

namespace AuxNs4304

variable {β : ℕ → ℕ}

section
open Matrix SchemeGaloisNs
open private AuxNs1000.aux_sym_339 AuxNs1974.aux_sym_339 AuxNs186.aux_decl_978 AuxNs6634.aux_decl_978
  AuxNs5040.exists_of_matrix_complex_lem from Proofs.Matrix.MatrixDetTraceEq2

theorem aux_lem_5847 (hβ : ∀ n, β n ≤ n) (s : AuxNs3176 β) : computableDef_148 β := by
  obtain ⟨S, hS, s⟩ := s
  obtain ⟨H, hH, f⟩ := aux_decl_115
  let t : ℕ → ℕ := fun n => S n + 16 * n
  have ht : Computable t := by fun_prop
  have hs : Computable fun n => t n * t n := aux_sym_9224.aux_sym_7783.mul ht ht
  have hk : Computable fun n => (H (t n)).factorial := aux_sym_9224.aux_sym_7783.aux_decl_18 (hH.comp ht)
  refine ⟨fun n => (t n * t n).factorial * (t n * t n * (t n * t n) + 1) ^ (t n * t n) +
    (H (t n)).factorial * (H (t n)).factorial, aux_sym_9224.aux_sym_7783.add (aux_sym_9224.aux_sym_7783.mul (aux_sym_9224.aux_sym_7783.aux_decl_18 hs)
      (aux_sym_9224.aux_sym_7783.pow (aux_sym_9224.aux_sym_7783.add (aux_sym_9224.aux_sym_7783.mul hs hs) (.const 1)) hs)) (aux_sym_9224.aux_sym_7783.mul hk hk),
    fun n K _ A e g F hb hd hK good => ?_⟩
  have dim := F.dim_eq
  subst dim
  obtain ⟨Ω, j, fac, -, aux_sym_5201, span⟩ := s n K A _ _ _ _ hb hd hK good F.exp_fld_19
  replace hd := hd.trans (hβ n)
  obtain ⟨j', aux_sym_745, pr⟩ := exists_of_matrix_complex_lem_16 fac.1
  obtain rfl : j = j' := aux_sym_5201.aux_lem_114 (aux_sym_5201.1.trans aux_sym_745.1.symm)
  have card : Fintype.card (Fin (8 * SchemeGaloisNs.dim A) ⊕ Fin (8 * SchemeGaloisNs.dim A)) ≤ t n := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact le_add_left (by omega)
  replace span : AuxNs4926 j (-J _ ℤ) (t n) := fun T hT => (span T hT).imp fun _ h =>
    ⟨h.1, AddSubgroup.closure_mono (fun _ => And.imp_right (·.trans (Nat.cast_le.2 (Nat.le_add_right _ _)))) h.2⟩
  exact ⟨AuxNs1000.aux_sym_339 (AuxNs6634.aux_decl_978 fac F.fld_501 F.kernel aux_sym_5201 (AuxNs186.aux_decl_978 pr card span))
    (Nat.factorial_dvd_factorial (Nat.le_add_right _ _)), (AuxNs5040.exists_of_matrix_complex_lem
      (fac.of_matrix_complex_lem_43 aux_sym_5201 (Nat.factorial_ne_zero _) (f _ j _ _ card pr span))
      (Nat.factorial_ne_zero _) F.fld_501 F.kernel).imp
      fun E h => AuxNs1974.aux_sym_339 h (Nat.dvd_factorial (by positivity) (Nat.le_add_left _ _))⟩

theorem aux_lem_26330 (hβ : ∀ n, β n ≤ n) (l : AuxNs128) (c : numberFieldRingHomComplexDef_14)
    (b : computableDef_148 β) (i : matrixComputableCardDef) : computableDef_25 β := by
  obtain ⟨H, hH, b⟩ := b
  obtain ⟨I, hI, i⟩ := i
  refine ⟨fun n => I (H n + 2 * n), hI.comp (by fun_prop), fun n K _ A e g F hb hg hK good χ hχ => ?_⟩
  obtain ⟨hd, E, hE⟩ := b n K A e g F hb hg hK good
  replace hg := hg.trans (hβ n)
  have hdvd : (H n).factorial ∣ (H n + 2 * n).factorial := Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
  exact i _ _ F.complex F.law χ E _ (by simp; omega) (AuxNs1000.aux_sym_339 hd hdvd) (AuxNs1974.aux_sym_339 hE hdvd)
    (c K A e g F χ hχ E _ hE) fun s a ha => (l K A A e g F F a ha).1 s

end

section
open Matrix NumberField Module AuxNs5712 AuxNs1944 aux_sym_4240 aux_sym_4240.aux_sym_7528 aux_sym_9917

theorem aux_lem_19011 (hβ : ∀ n, β n ≤ n) (f : matrixComplexComputableDef) (q : numberFieldMatrixFinrankDef_11) (s : AuxNs3176 β) :
    computableDef_171 β := by
  obtain ⟨F, hF, f⟩ := f
  obtain ⟨Q, hQ, q⟩ := q
  obtain ⟨S, hS, s⟩ := s
  have := computable_lem_25
  have hH : Computable fun x : ℕ × ℕ => Q (auxDef_6245 (x.1 + 8 + x.2.factorial) + S x.1 +
      (9 * x.1 + (F (S x.1 + 16 * x.1 + x.2)).factorial)) := by
    generalize auxDef_6245 = p at this ⊢
    fun_prop
  refine ⟨fun n k => Q (auxDef_6245 (n + 8 + k.factorial) + S n + (9 * n + (F (S n + 16 * n + k)).factorial)),
    hH, fun n k K _ A σ U t u hb hA hK good x Ω ⟨h_step_54887, N, hN, ker, exp⟩ => ?_⟩
  obtain ⟨W, j, factor, low, aux_sym_5201, span⟩ := s n K A σ U t u hb hA hK good x
  replace hb := hb.trans (hβ n)
  replace hA := hA.trans (hβ n)
  have inside := f _ _ (S n + 16 * n + k) _ W j Ω (by omega) factor aux_sym_5201 (span.mono (by omega))
    ⟨h_step_54887, N, hN, ker, fun v aux_sym_6589 => by
      obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left k (S n + 16 * n))
      rw [ha, mul_nsmul]
      exact nsmul_mem (exp v aux_sym_6589) a⟩
  have k₀ := k.factorial_ne_zero
  obtain ⟨T, out, -⟩ := aux_lem_15662 K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := aux_lem_8347 (A := aux_sym_3836 A) (g := SchemeGaloisNs.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_step_54887 hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := number_field_finrank_le_of_matrix_lem_2 (n := n + 8 + k.factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.aux_decl_215 k₀ r)
    (by omega) k₀ le_add_self fun _ => B.aux_sym_4565 k₀ r
  exact eq ▸ q _ _ _ _ L z W (le_add_left (by omega)) (Nat.factorial_ne_zero _)
    (le_add_right (le_add_right (le_add_right deg))) factor.1 (low.mono (le_add_right le_add_self)) (eq.symm ▸ inside)

end

section
open AuxNs5712 AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module aux_sym_4240 aux_sym_4240.aux_sym_7528 NumberField Height

attribute [local irreducible] Computable in
theorem aux_lem_26439 (hβ : ∀ n, β n ≤ n) (h : computableDef_171 β) : complexComputableDef_3 β := by
  obtain ⟨H, hH, h⟩ := h
  obtain ⟨Q, hQ, q⟩ := aux_sym_1165
  obtain ⟨B, hB, b⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ n t, ∃ D, (((16 * t) ^ 2) ^ (2 * n)).factorial * n +
      (16 * t) ^ 2 = D ∧ D + 3 ^ (auxDef_5311 D * (n * n.factorial + n + 1)) + (auxDef_743 (n + t) + 3 ^
        (auxDef_5311 (auxDef_743 (n + t)) * (n * n.factorial + n + 1))) + (H n t + (n + n + 1 + t)) = B (n, t) := by
    have c₁ : Computable fun x : ℕ × ℕ => (((16 * x.2) ^ 2) ^ (2 * x.1)).factorial * x.1 + (16 * x.2) ^ 2 := by
      fun_prop
    have c₂ : Computable auxDef_743 := by
      unfold auxDef_743
      fun_prop
    have c₃ : Computable fun x : ℕ × ℕ => x.2 + 3 ^ (auxDef_5311 x.2 * (x.1 * x.1.factorial + x.1 + 1)) := by
      have := computable_lem_507
      generalize auxDef_5311 = τ at this ⊢
      fun_prop
    exact ⟨_, aux_sym_7783.add (aux_sym_7783.add (c₃.comp (.pair .fst c₁)) (c₃.comp (.pair .fst (c₂.comp (aux_sym_7783.add .fst .snd)))))
      (aux_sym_7783.add hH (by fun_prop : Computable fun x : ℕ × ℕ => x.1 + x.1 + 1 + x.2)), fun _ _ => ⟨_, rfl, rfl⟩⟩
  have hT : Computable fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B := by fun_prop
  refine ⟨fun n t => (fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B) (B (n, t)), hT.comp hB,
    fun n t K _ A e g F hb' hg' hK good k M X M₀ aux_sym_5046 d c => ?_⟩
  have hb := hb'.trans (hβ n)
  have hg := hg'.trans (hβ n)
  obtain ⟨D, hD, b⟩ := b n t
  beta_reduce
  generalize B (n, t) = B at b ⊢
  obtain ⟨L', _, aux_sym_10888, h_step_7047, fix⟩ := F.aux_eq_zero_lem_2061 c (N := (16 * M) ^ 2) (D := D) (by positivity) hb hg
    (by rw [← hD]; gcongr) hK good
  obtain rfl := F.dim_eq
  obtain ⟨N, hN, map⟩ := c.1
  have kt : k ≤ t := (Nat.le_of_dvd M₀.bot_lt ((dvd_mul_left _ _).trans d)).trans aux_sym_5046
  have h_step_21241 : 8 ∣ M := .trans (.mul_right (by decide) _) d
  have aux_sym_745 (m : AuxNs257 (SchemeGaloisNs.dim A) → ℤ) :
      aux_sym_5201 X.Ω (aux_sym_5846 (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    simp [fromCols_mulVec, AuxNs2092.K.aux_sym_5201]
    rfl
  have ker (z) (o : F.exp (N *ᵥ z) = 0) :
      ∃ m : AuxNs257 (SchemeGaloisNs.dim A) → ℤ, z = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    obtain ⟨P, hP⟩ := X.aux_sym_5808.aux_lem_29120
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, (congrFun hP _).trans (aux_sym_745 (Sum.elim l.1 l.2))⟩
  have exp (m : AuxNs257 (SchemeGaloisNs.dim A) → ℤ) : k • F.exp (N *ᵥ fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0 := by
    rw [← aux_sym_745, ← map, ← map_nsmul, X.exponent]
  have low := h n t K A _ _ _ _ hb' hg' hK good F.exp_fld_19 X.Ω
   ⟨X.aux_sym_5808, N, hN, fun z o => (ker z o).imp fun _ => Eq.symm, by
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := Nat.dvd_factorial X.ne_zero.bot_lt kt
    rw [ha, mul_nsmul]
    exact nsmul_mem (show _ ∈ F.exp.ker from (F.exp.map_nsmul _ _).trans (exp m)) a⟩
  obtain ⟨S, out, size⟩ := aux_lem_15662 K n
  obtain ⟨e', ε, _, _, Y, ρ, aux_sym_8675, eq', -, r⟩ := aux_lem_8347 (A := aux_sym_3836 A) (g := SchemeGaloisNs.dim A) (u := F.exp) rfl
    ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩ X.aux_sym_5808 hN X.ne_zero ker exp
  obtain ⟨L, _, z, eq, deg, aux_sym_8326⟩ := number_field_finrank_le_of_matrix_lem_2 (n := n + t) (le_add_right hb) (le_add_right hg) M₀
    (le_add_left aux_sym_5046) h_step_21241 (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (aux_sym_8675.aux_decl_215 X.ne_zero r)
    (by omega) X.ne_zero (le_add_left kt) fun _ => aux_sym_8675.aux_sym_4565 X.ne_zero r
  replace aux_sym_8326 := le_of_log_lem_11 hK size aux_sym_8326
  replace eq := eq.trans eq'
  have aux_sym_5355 := eq' ▸ Y.aux_sym_5355
  generalize 3 ^ (auxDef_5311 D * _) = x₁, 3 ^ (auxDef_5311 _ * _) = x₂, auxDef_743 _ = x₃ at b deg aux_sym_8326 h_step_7047
  have hL : finrank ℚ L ≤ B := deg.trans (by omega)
  have ht := q _ _ 1 M B L z _ (by omega) one_ne_zero M₀ hL z.aux_sym_5808 (eq ▸ low.mono (by omega)) (of_matrix_complex_lem_60 _)
  obtain ⟨ω, l₁, o₁, f₁⟩ := complex_le_of_number_field_finrank_lem z.i hL (aux_sym_8326.trans (by omega))
  obtain ⟨ω', l₂, o₂, f₂⟩ := complex_le_of_number_field_finrank_lem (B := B) (e.comp (algebraMap L' aux_sym_4014)) (aux_sym_10888.trans (by omega))
    (h_step_7047.trans (by omega))
  obtain ⟨s, hs, o, f⟩ := complex_le_lem_18 o₁ o₂
  obtain ⟨b₀, n₀⟩ := Function.ne_iff.1 (ne_zero_of_matrix_complex_lem_14 X.aux_sym_5808 (even_iff_two_dvd.2 (.trans (by decide) h_step_21241)) M₀)
  have val := fun a x => X.le_of_number_field_lem_109 M₀ d z eq b₀ a (x := x)
  refine ⟨(aux_sym_1156 M X.Ω b₀)⁻¹, ω + s * ω', inv_ne_zero n₀, ⟨(l₁.add ((aux_lem_14188 s).mul l₂)).mono ?_,
    (Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (o.trans (Nat.cast_le.2 (by omega))),
    fun σ u => fix σ (f₂ _ (f _ u).2)⟩, fun a => ⟨⟨fun m x m₀ hx => ?_, fun x hx => ?_⟩, fun σ u x hx => ?_⟩⟩
  · exact_mod_cast (by omega)
  · exact X.aux_lem_7124 M₀ d aux_sym_5355 n₀ a m₀ hx
  · obtain ⟨y, v, l⟩ := val a x hx
    exact ⟨L, _, _, z.i, y, v.symm, (l.trans ht).trans ((Nat.cast_le.2 le_add_self).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)))⟩
  · obtain ⟨y, v, -⟩ := val a x hx
    rw [v, f₁ σ (f σ u).1]

end

open AuxNs2092.K Module NumberField SchemeGaloisNs

attribute [local irreducible] Computable in
theorem AuxNs3176.aux_lem_11746 (hβ : ∀ n, β n ≤ n) (s : AuxNs3176 β) : ∃ H : ℕ × ℕ → ℕ, Computable H ∧
    ∀ (K : AuxStruct297) [NumberField K] n N (A : AuxNs4256 K), 2 ≤ n → n ≤ N → finrank ℚ K ≤ min (β N) n → (discr K).natAbs ≤ n →
      auxDef_3244 (β N) n A → ∃ k m, ∃ c : AuxNs5881 (dim A) k m, c.AuxNs91 K n ∧ c.aux_sym_270 (H (n, N)) ∧ c.AuxNs566 A := by
  obtain ⟨k, hk, covers⟩ := aux_lem_25095 aux_lem_23764 (aux_lem_26330 hβ aux_lem_28313 aux_lem_27006
    (aux_lem_5847 hβ s) (aux_lem_27443 aux_lem_15402))
  obtain ⟨B, hB, aux_sym_6539⟩ := aux_lem_26439 hβ (aux_lem_19011 hβ aux_sym_3458 aux_sym_10552 s)
  obtain ⟨r, hr, e₁⟩ : ∃ r : ℕ → ℕ, Computable r ∧ ∀ N, auxDef_1742 N (16 * (k N).factorial) = r N :=
    ⟨_, by unfold auxDef_1742; fun_prop, fun _ => rfl⟩
  obtain ⟨l, hl, e₂⟩ : ∃ l : ℕ → ℕ, Computable l ∧ ∀ N, auxDef_9565 N (k N).factorial = l N :=
    ⟨_, by simp only [auxDef_9565, e₁]; fun_prop, fun _ => rfl⟩
  obtain ⟨b, hb, e₃⟩ : ∃ b : ℕ → ℕ, Computable b ∧ ∀ N, B N (l N) = b N := ⟨_, hB.comp .id hl, fun _ => rfl⟩
  obtain ⟨t, ht, e₄⟩ : ∃ t : ℕ → ℕ, Computable t ∧ ∀ N, aux_decl_888 (b N) (b N) = t N :=
    ⟨_, by unfold aux_decl_888; fun_prop, fun _ => rfl⟩
  obtain ⟨D, hD, eq⟩ : ∃ D : ℕ × ℕ → ℕ, Computable D ∧ ∀ x : ℕ × ℕ, auxDef_6211 x.2 x.1 (k x.2).factorial (b x.2) +
      x.1 * b x.2 * (2 * auxDef_9565 x.2 (k x.2).factorial ^ 2) + b x.2 = D x := by
    refine ⟨_, ?_, fun _ => rfl⟩
    simp only [auxDef_6211, e₁, e₂, e₄]
    unfold aux_decl_888
    fun_prop
  obtain ⟨H, hH, eq'⟩ : ∃ H : ℕ × ℕ → ℕ, Computable H ∧ ∀ x, 3 ^ (D x * D x) = H x := ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨fun x => (H x * H x) ^ H x * 2 ^ H x * H x ^ H x + H x + ((k x.2).factorial + D x + D x), by fun_prop,
    fun K _ n N A hn le hd aux_sym_8326 ⟨d₂, good⟩ => ?_⟩
  obtain ⟨d₁, d₃⟩ := le_min_iff.1 hd
  have hK := And.intro (d₃.trans le) (aux_sym_8326.trans le)
  have aux_sym_6883 := fun w E (o : N < AuxNs79.p E) => good w E (le.trans_lt o)
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : aux_sym_4014 →+* ℂ := (IsAlgClosed.lift : aux_sym_4014 →ₐ[ℚ] ℂ)
  obtain ⟨F⟩ := ((aux_lem_23764 K).2 A e).1
  obtain ⟨X, cover⟩ := covers N K A e _ F d₁ d₂ hK aux_sym_6883
  have k₀ := X.ne_zero
  obtain ⟨c, ω, c₀, h, low⟩ := aux_sym_6539 N (auxDef_9565 N (k N).factorial) K A e _ F d₁ d₂ hK aux_sym_6883 _
    (auxDef_9565 (dim A) (k N).factorial) X (by unfold auxDef_9565 auxDef_1742; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (aux_le_lem_9293 (by omega) (d₂.trans (hβ N)))))
    ((dvd_mul_right _ _).mul_right _) cover
  rw [e₂, e₃] at h low
  obtain ⟨m, C, p, q, u, -⟩ := AuxNs4304.aux_lem_11746 aux_lem_23764 aux_lem_28313 aux_lem_24394 aux_lem_12097 cover
    (d₂.trans (hβ N)) hn d₃ ((aux_lem_26626 K n).2 fun p _ lt q => lt.not_ge ((Nat.le_of_dvd
      (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans aux_sym_8326)) ⟨le_rfl, good⟩ c₀ h low (eq (n, N))
        (eq' (n, N))
  exact ⟨_, m, C, p, q, u⟩

end AuxNs4304
