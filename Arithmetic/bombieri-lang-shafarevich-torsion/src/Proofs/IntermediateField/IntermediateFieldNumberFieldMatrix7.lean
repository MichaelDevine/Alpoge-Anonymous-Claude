import Proofs.NumberField.NumberFieldMatrixLinearMap5
import Proofs.NumberField.NumberFieldPadicIdeal
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankIff

namespace AuxNs4304

open AuxNs2092.K Matrix Module NumberField IntermediateField SchemeGaloisNs AuxNs1944.AuxNs5077 aux_sym_9224.aux_sym_7783
open private AuxNs186.aux_decl_978 AuxNs6634.aux_decl_978 AuxNs5040.exists_of_matrix_complex_lem from Proofs.Matrix.MatrixDetTraceEq2

def numberFieldFinrankComputableDef_5 : Prop := ∀ [Primcodable aux_sym_4014], computableDef_38 →
  ∃ R : ℕ × (aux_sym_4014 × aux_sym_4014) × ℕ → List listDef_93, Computable R ∧ ∀ (E b : ℕ) (α : aux_sym_4014) [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯),
    (∀ x ∈ R (E, (α, (δ : ℚ⟮α⟯)), b), ∃ A : AuxNs4256 ℚ⟮α⟯, aux_decl_507 b (δ : ℚ⟮α⟯) A ∧ AuxNs5676 x A) ∧
      ∀ M C, auxDef_7746 M C → (∀ g, auxDef_8533 g ∣ M g) → sumDef_214 M C b ≤ E → finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
        ∀ A : AuxNs4256 ℚ⟮α⟯, aux_decl_507 b (δ : ℚ⟮α⟯) A → ∃ x ∈ R (E, (α, (δ : ℚ⟮α⟯)), b), AuxNs5676 x A

theorem exists_of_matrix_lem_11 {κ : Type} [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) :
    ∃ t, AuxNs4926 j E t := by
  obtain ⟨s, hs⟩ : (matrixSubringComapDef j).toAddSubgroup.toIntSubmodule.FG := IsNoetherian.noetherian _
  refine ⟨s.sup fun T => (matrixTraceDef E T).toNat, fun T hT => ⟨1, one_ne_zero, ?_⟩⟩
  rw [one_smul]
  refine AddSubgroup.closure_mono (h := s) (fun S hS => ?_) ?_
  · exact ⟨hs.le (Submodule.subset_span hS), (Int.self_le_toNat _).trans
      (Nat.cast_le.2 (Finset.le_sup (f := fun T => (matrixTraceDef E T).toNat) hS))⟩
  · rw [← Submodule.span_int_eq_addSubgroupClosure, hs]
    exact hT

theorem aux_lem_29781 {K : AuxStruct297} [NumberField K] (A : AuxNs4256 K) : auxDef_10164 A := fun e g F => by
  obtain rfl := F.dim_eq
  obtain ⟨n, good⟩ := (aux_sym_1929 K A).1
  obtain ⟨Ω, fac, -⟩ := number_field_matrix_ne_zero_lem_6 (finrank ℚ K + dim A) (n + finrank ℚ K + (discr K).natAbs) K A _ _ _ _
    le_self_add le_add_self ⟨by omega, le_add_self⟩ (fun w E l => good w E (by omega)) F.exp_fld_19
  obtain ⟨j, aux_sym_5201, pr⟩ := exists_of_matrix_complex_lem_16 fac.1
  obtain ⟨t, span⟩ := exists_of_matrix_lem_11 j (-J _ ℤ)
  replace span := span.mono (le_self_add (b := Fintype.card (Fin (8 * dim A) ⊕ Fin (8 * dim A))))
  obtain ⟨H, -, f⟩ := aux_decl_115
  obtain ⟨I, -, i⟩ := aux_lem_27443 aux_lem_15402
  obtain ⟨χ, hχ⟩ := (aux_lem_23764 K).1
  obtain ⟨d, d₀, dual⟩ : ∃ d, 0 < d ∧ AuxNs1000 F.complex d := ⟨_, Nat.factorial_pos _,
    AuxNs6634.aux_decl_978 fac F.fld_501 F.kernel aux_sym_5201 (AuxNs186.aux_decl_978 pr le_add_self span)⟩
  obtain ⟨k, k₀, E, hE⟩ : ∃ k, 0 < k ∧ ∃ E, AuxNs1974 F.complex E k := ⟨_, by positivity,
    AuxNs5040.exists_of_matrix_complex_lem (fac.of_matrix_complex_lem_43 aux_sym_5201 (Nat.factorial_ne_zero _)
      (f _ j _ _ le_add_self pr span)) (Nat.factorial_ne_zero _) F.fld_501 F.kernel⟩
  obtain ⟨E', h_step_42058, inv⟩ := i _ _ F.complex F.law χ E (d + k + Fintype.card (AuxNs257 (dim A))) le_add_self
    (dual.aux_sym_339 (Nat.dvd_factorial d₀ (by omega))) (hE.aux_sym_339 (Nat.dvd_factorial k₀ (by omega)))
    (aux_lem_27006 K A e _ F χ hχ E _ hE) fun s a ha => (aux_lem_28313 K A A e _ F F a ha).1 s
  exact ⟨_, F.aux_lem_19667 hχ h_step_42058 (Nat.factorial_ne_zero _) inv⟩

theorem AuxNs3176.number_field_finrank_le_lem_34 {β : ℕ → ℕ} (hβ : ∀ n, β n ≤ n) (s : AuxNs3176 β) :
    ∃ H : ℕ × ℕ → ℕ, Computable H ∧
    ∀ (K : AuxStruct297) [NumberField K] n N (A : AuxNs4256 K), 2 ≤ n → n ≤ N → finrank ℚ K ≤ min (β N) n → (discr K).natAbs ≤ n →
      auxDef_3244 (β N) n A → ∃ k m, ∃ c : AuxNs5881 (dim A) k m,
        9 ∣ k ∧ c.AuxNs91 K n ∧ c.aux_sym_270 (H (n, N)) ∧ c.AuxNs566 A := by
  obtain ⟨k, hk, aux_sym_843, covers⟩ := (aux_lem_25095 aux_lem_23764 (aux_lem_26330 hβ aux_lem_28313 aux_lem_27006
    (aux_lem_5847 hβ s) (aux_lem_27443 aux_lem_15402))).aux_lem_57 6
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
  exact ⟨_, m, C, .trans (by decide) (Nat.factorial_dvd_factorial (aux_sym_843 N)), p, q, u⟩

theorem computable_sum_mem_lem_3 {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ → ℕ} (hn : Computable n)
    (hf : Computable₂ f) : Computable fun a => ∑ i ∈ Finset.range (n a), f a i :=
  (computable_sum_of_list_lem_4 (map (aux_lem_230 hn) hf)).of_eq fun a => by
    induction n a <;> simp [List.range_succ, Finset.sum_range_succ, *]

theorem computable_lem_417 {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (hM : Computable M) (hC : Computable₂ C) :
    Computable (sumDef_214 M C) := by
  have p : Computable auxDef_5965 := by
    unfold auxDef_5965
    fun_prop
  have n : Computable fun b : ℕ => 32 * b + 1 := by fun_prop
  have d : Computable AuxNs5712.auxDef_743 := by
    unfold AuxNs5712.auxDef_743
    fun_prop
  have D := d.comp (add p (computable_sum_mem_lem_3 n (hM.comp .snd).to₂))
  have q : Computable fun x : ℕ × ℕ => M x.2 ^ x.2 := pow (hM.comp .snd) .snd
  exact add D (computable_sum_mem_lem_3 n (add (mul (mul q q) (mul q q))
    (computable_sum_mem_lem_3 (add (D.comp .fst) (.const 1)) (hC.comp (snd .fst) .snd).to₂)).to₂)

theorem aux_lem_11289 : numberFieldFinrankComputableDef_5 := by
  intro _ field
  obtain ⟨β, hβ, s, aux_sym_9646⟩ := aux_lem_28258
  obtain ⟨H, hH, complete⟩ := s.number_field_finrank_le_lem_34 hβ
  obtain ⟨R, hR, search⟩ := aux_lem_21182 (fun f => aux_lem_16820 f) field
  obtain ⟨N, hN, level⟩ := aux_lem_8729 field
  have π : Computable fun x : (ℕ × (aux_sym_4014 × aux_sym_4014) × ℕ) × ℕ => x.1.2 := snd .fst
  refine ⟨_, AuxNs255.computable_of_list_lem_22 (aux_lem_230 (add (snd .snd) (.const 1))) (hR.comp (((aux_decl_90 π).pair (hN.comp π)).pair
    (Computable.snd.pair (hH.comp ((hN.comp π).pair (add (hN.comp π) (aux_decl_90 .fst))))))), fun E b α _ x => ?_⟩
  obtain ⟨h₂, h₃, aux_sym_8326, aux_sym_7269⟩ := level α (x : ℚ⟮α⟯) b
  have two : (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : aux_sym_4014) = 2 * ((x : ℚ⟮α⟯) : aux_sym_4014) := rfl
  have three : (((3 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : aux_sym_4014) = 3 * ((x : ℚ⟮α⟯) : aux_sym_4014) := rfl
  refine ⟨fun y hy => ?_, fun M C θ d p deg o A good => ?_⟩
  · obtain ⟨g, hg, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨k, m, c, nine, valid, test, test', aux_sym_7209⟩ := (search α _ _ g _).1 y hy
    obtain ⟨A, dim, h_step_31642, -⟩ := valid.aux_lem_18434
    rw [← two] at test
    rw [← three] at test'
    exact ⟨A, ⟨dim.trans_le (Nat.lt_succ_iff.1 (List.mem_range.1 hg)), (norm_iff_lem_13 x).2
      ⟨(valid.aux_iff_lem_1946 h_step_31642 x).1 test,
        (valid.norm_iff_of_number_field_lem nine (fun B _ _ => aux_lem_29781 B) h_step_31642 x).1 test'⟩⟩, aux_sym_7209 A h_step_31642⟩
  · have hb := aux_sym_9646 M C θ d b _ (le_add_right h₃) (le_add_left p)
    obtain ⟨p, q⟩ := (norm_iff_lem_13 x).1 good.2
    obtain ⟨k, m, c, nine, valid, small, h_step_31642⟩ := complete _ _ _ A h₂ le_self_add
      (le_min (deg.trans hb) (deg.trans h₃)) aux_sym_8326 ⟨good.1.trans hb, fun w E l => p w E
        (le_antisymm (aux_sym_3266 (E.e.comp (algebraMap ℚ⟮α⟯ aux_sym_4014)) (2 * x)) (two ▸ aux_sym_7269 _ E.e (by simpa using o) l))⟩
    have test := (valid.aux_iff_lem_1946 h_step_31642 x).2 p
    have test' := (valid.norm_iff_of_number_field_lem nine (fun B _ _ => aux_lem_29781 B) h_step_31642 x).2 q
    rw [two] at test
    rw [three] at test'
    obtain ⟨y, hy, aux_sym_7209⟩ := (search α _ _ _ _).2 k m c nine valid test test' small
    exact ⟨y, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hy⟩, aux_sym_7209 A h_step_31642⟩

end AuxNs4304
