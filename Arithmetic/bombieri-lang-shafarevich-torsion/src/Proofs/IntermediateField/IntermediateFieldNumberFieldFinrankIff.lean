import Proofs.NumberField.NumberFieldRingHomAlgHomLe
import Proofs.NumberField.NumberFieldMatrixLinearMapInjective2
import Proofs.IntermediateField.IntermediateFieldMatrixComputableEq2

namespace AuxNs4304

open SchemeGaloisNs NumberField IntermediateField AuxNs1944.AuxNs5077

section
variable {K : AuxStruct297} [NumberField K] {g k m n : ℕ} {c : AuxNs5881 g k m} {β : ℕ → ℕ}

omit [NumberField K] in
theorem norm_iff_lem_13 {A : AuxNs4256 K} (x : 𝓞 K) : (∀ (w : AuxNs5604 K) (E : AuxNs79 w), ‖E.e (x : K)‖ = 1 → AuxNs6688 A w) ↔
    (∀ (w : AuxNs5604 K) (E : AuxNs79 w), ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 → AuxNs6688 A w) ∧
      ∀ (w : AuxNs5604 K) (E : AuxNs79 w), ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1 → AuxNs6688 A w := by
  simp only [norm_iff_lem_2]
  refine ⟨fun h => ⟨fun w E o => h w E (mt (w.asIdeal.mul_mem_left 2) o),
    fun w E o => h w E (mt (w.asIdeal.mul_mem_left 3) o)⟩, fun h w E o => ?_⟩
  by_cases p : 2 * x ∈ w.asIdeal
  · exact h.2 w E fun q => o (by simpa only [show 3 * x - 2 * x = x by ring] using w.asIdeal.sub_mem q p)
  · exact h.1 w E p

theorem AuxNs5881.AuxNs91.aux_lem_29781 (covers : AuxNs295 β) (v : c.AuxNs91 K n) (h₂ : 2 ≤ n)
    (deg : Module.finrank ℚ K ≤ min (β n) n) (aux_sym_8326 : (discr K).natAbs ≤ n) (hg : g ≤ β n) (B : AuxNs4256 K)
    (dim : dim B = g) (d : c.AuxNs566 B) : auxDef_10164 B := by
  obtain ⟨A, good, a, a₀, ha⟩ := aux_lem_27894 aux_lem_24394 g k m c K n h₂ v
  obtain ⟨b, b₀, hb⟩ := d
  obtain ⟨H, -, h⟩ := covers
  exact fun e _ F => ⟨_, h n K B e _ F (deg.trans (min_le_left _ _)) ((F.dim_eq.symm.trans dim).trans_le hg)
    ⟨deg.trans (min_le_right _ _), aux_sym_8326⟩ fun w E l =>
      (aux_lem_10412 b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).aux_lem_30702 (good.2 w E l)⟩

end

variable [Primcodable aux_sym_4014]

theorem computable_le_lem_9 (field : computableDef_38) {β : ℕ → ℕ} (covers : AuxNs295 β) (complete : numberFieldFinrankComputableDef β) :
    ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → numberFieldFinrankListDef_4 R b := by
  obtain ⟨H, hH, complete⟩ := complete
  obtain ⟨R, hR, search⟩ := aux_lem_21182 (fun f => aux_lem_16820 f) field
  obtain ⟨N, hN, level⟩ := aux_lem_8729 field
  refine ⟨fun x => (List.range (x.2 + 1)).flatMap fun g => R ((x.1, N x), g, H (N x)), aux_sym_9224.aux_sym_7783.computable_of_list_lem
    (aux_sym_9224.aux_sym_7783.aux_lem_230 (aux_sym_9224.aux_sym_7783.add .snd (.const 1))) (h := fun (x : (aux_sym_4014 × aux_sym_4014) × ℕ) g => R ((x.1, N x), g, H (N x)))
    (hR.comp (((aux_sym_9224.aux_sym_7783.aux_decl_90 .fst).pair (hN.comp .fst)).pair (Computable.snd.pair (hH.comp (hN.comp .fst))))),
    fun b hb α δ _ deg m o i => ?_⟩
  obtain ⟨h₂, h₃, aux_sym_8326, aux_sym_7269⟩ := level α δ b
  replace deg := le_min (deg.trans (hb _ h₃)) (deg.trans h₃)
  obtain ⟨x, rfl⟩ : ∃ x : 𝓞 ℚ⟮α⟯, ((x : ℚ⟮α⟯) : aux_sym_4014) = δ :=
    ⟨⟨⟨δ, m⟩, (isIntegral_algHom_iff (ℚ⟮α⟯.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 i⟩, rfl⟩
  have two : (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : aux_sym_4014) = 2 * ((x : ℚ⟮α⟯) : aux_sym_4014) := rfl
  have three : (((3 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : aux_sym_4014) = 3 * ((x : ℚ⟮α⟯) : aux_sym_4014) := rfl
  refine ⟨fun y hy => ?_, fun A good => ?_⟩
  · obtain ⟨g, hg, hy⟩ := List.mem_flatMap.1 hy
    replace hg := Nat.lt_succ_iff.1 (List.mem_range.1 hg)
    obtain ⟨k, m, c, nine, valid, test, test', aux_sym_7209⟩ := (search α _ _ g _).1 y hy
    obtain ⟨A, dim, h_step_31642, -⟩ := valid.aux_lem_18434
    rw [← two] at test
    rw [← three] at test'
    exact ⟨A, ⟨dim.trans_le hg, (norm_iff_lem_13 x).2 ⟨(valid.aux_iff_lem_1946 h_step_31642 x).1 test, (valid.norm_iff_of_number_field_lem nine
      (valid.aux_lem_29781 covers h₂ deg aux_sym_8326 (hg.trans (hb _ h₃))) h_step_31642 x).1 test'⟩⟩, aux_sym_7209 A h_step_31642⟩
  · obtain ⟨p, q⟩ := (norm_iff_lem_13 x).1 good.2
    obtain ⟨k, m, c, nine, valid, small, h_step_31642⟩ := complete _ _ A h₂ deg aux_sym_8326 ⟨good.1.trans (hb _ h₃),
      fun w E l => p w E (le_antisymm (aux_sym_3266 (E.e.comp (algebraMap ℚ⟮α⟯ aux_sym_4014)) (2 * x)) (two ▸ aux_sym_7269 _ E.e o l))⟩
    have test := (valid.aux_iff_lem_1946 h_step_31642 x).2 p
    have test' := (valid.norm_iff_of_number_field_lem nine (valid.aux_lem_29781 covers h₂ deg aux_sym_8326 (good.1.trans (hb _ h₃)))
      h_step_31642 x).2 q
    rw [two] at test
    rw [three] at test'
    obtain ⟨y, hy, aux_sym_7209⟩ := (search α _ _ _ _).2 k m c nine valid test test' small
    exact ⟨y, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hy⟩, aux_sym_7209 A h_step_31642⟩

theorem AuxNs3176.computable_le_lem_9 (field : computableDef_38) {β : ℕ → ℕ} (h : AuxNs3176 β)
    (hβ : Computable β) : ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → numberFieldFinrankListDef_4 R b :=
  have covers := aux_lem_25095 aux_lem_23764 (h.of_computable_lem_2 hβ)
  AuxNs4304.computable_le_lem_9 field covers (of_computable_lem_19 hβ aux_lem_23764 aux_lem_28313 covers
    (of_computable_lem_61 hβ (h.aux_sym_4143 hβ)) aux_lem_24394 aux_lem_26626 aux_lem_12097)

theorem computable_exists_lem_5 (field : computableDef_38) (h : AuxNs2565.AuxNs417 ∨ aux_sym_5167.aux_sym_6953.numberFieldMatrixFinrankDef_14) (b : ℕ) :
    ∃ R, Computable R ∧ numberFieldFinrankListDef_4 R b :=
  have ⟨_, _, h, level⟩ := aux_exists_lem_469 h
  ((aux_lem_10568 h level b).computable_le_lem_9 field (.const b)).imp fun _ k => ⟨k.1, k.2 b fun _ _ => le_rfl⟩

omit [Primcodable aux_sym_4014] in
theorem aux_lem_5899 : computableDef_76 := ⟨aux_exists_lem_492, fun field =>
  ⟨fun h => computable_exists_lem_5 field (.inl h), fun h =>
    ((aux_lem_3599 h).computable_le_lem_9 field .id).imp fun _ k => ⟨k.1, fun b => k.2 b fun _ l => l⟩⟩⟩

end AuxNs4304
