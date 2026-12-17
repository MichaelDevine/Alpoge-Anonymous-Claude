import Proofs.NumberField.NumberFieldMatrixLinearMap9
import Proofs.IntermediateField.IntermediateFieldMatrixComputableEq
import Proofs.General.AuxLemmas139

namespace AuxNs4304

open SchemeGaloisNs NumberField IntermediateField AuxNs1944.AuxNs5077

section
variable {K : AuxStruct297} [NumberField K] {g k m n : ℕ} {c : AuxNs5881 g k m} {A : AuxNs4256 K}

omit [NumberField K] in
theorem norm_iff_lem_2 {w : AuxNs5604 K} (E : AuxNs79 w) (x : 𝓞 K) : ‖E.e (x : K)‖ = 1 ↔ x ∉ w.asIdeal := by
  rw [E.above, not_lt]
  exact ⟨fun h => h.ge, le_antisymm (aux_sym_3266 (E.e.comp (algebraMap K aux_sym_4014)) x)⟩

theorem AuxNs5881.AuxNs91.aux_iff_lem_1946 (v : c.AuxNs91 K n) (d : c.AuxNs566 A) (x : 𝓞 K) :
    c.aux_decl_507 K ((2 * x : 𝓞 K) : K) ↔ ∀ (w : AuxNs5604 K) (E : AuxNs79 w), ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 → AuxNs6688 A w := by
  have odd {w : AuxNs5604 K} (E : AuxNs79 w) (h : ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1) : ¬ aux_sym_4569 w 2 := fun o =>
    (norm_iff_lem_2 E _).1 h (w.asIdeal.mul_mem_right x (by simpa [aux_sym_4569] using o))
  refine ⟨fun h w E u => (v.aux_iff_lem_128 d w (odd E u)).2 fun E' => ?_, fun h => ?_⟩
  · replace u := (norm_iff_lem_2 E' _).2 ((norm_iff_lem_2 E _).1 u)
    refine ⟨fun a b => ?_, fun s f l a ha t e i j => h.fixed l a ha t e i j E'.p E'.e s u f⟩
    obtain ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩ := h.aux_sym_5199 a b E'.p E'.e u
    exact ⟨b', t, e, o⟩
  have key (p : ℕ) [Fact p.Prime] (ι : aux_sym_4014 →+* PadicAlgCl p) (u : ‖ι ((2 * x : 𝓞 K) : K)‖ = 1) :=
    let E : AuxNs79 (aux_decl_50 (ι.comp (algebraMap K aux_sym_4014))) := ⟨p, ι, fun _ => Iff.rfl⟩
    (v.aux_iff_lem_128 d _ (odd E u)).1 (h _ E u) E
  refine ⟨fun a b p _ ι u => ?_, fun l a ha t e i j p _ ι s u f => (key p ι u).2 s f l a ha t e i j⟩
  obtain ⟨b', t, e, o⟩ := (key p ι u).1 a b
  exact ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩

end

variable [Primcodable aux_sym_4014]

theorem aux_lem_8729 (field : computableDef_38) : ∃ N : (aux_sym_4014 × aux_sym_4014) × ℕ → ℕ, Computable N ∧
    ∀ (α δ : aux_sym_4014) (b : ℕ) [NumberField ℚ⟮α⟯], 2 ≤ N ((α, δ), b) ∧ b ≤ N ((α, δ), b) ∧
      (discr ℚ⟮α⟯).natAbs ≤ N ((α, δ), b) ∧ ∀ (p : ℕ) [Fact p.Prime] (ι : aux_sym_4014 →+* PadicAlgCl p), δ ≠ 0 →
        N ((α, δ), b) < p → 1 ≤ ‖ι (2 * δ)‖ := by
  have : aux_sym_9224.aux_sym_7783.ComputableClass := ⟨field.1, field.2⟩
  obtain ⟨S, hS, s⟩ := aux_sym_9224.AuxNs810.computable_list_iff_lem_7
  obtain ⟨Φ, hΦ, d⟩ := aux_sym_9224.number_field_finrank_le_lem_27
  have h : Computable fun x : (aux_sym_4014 × aux_sym_4014) × ℕ => (S [x.1.1, 2 * x.1.2]).2 :=
    aux_sym_9224.aux_sym_7783.snd (hS.comp (Computable.list_cons.comp (aux_sym_9224.aux_sym_7783.aux_decl_90 .fst) (Computable.list_cons.comp (field.2.comp (.const 2) (aux_sym_9224.aux_sym_7783.snd .fst)) (.const []))))
  refine ⟨_, aux_sym_9224.aux_sym_7783.add (aux_sym_9224.aux_sym_7783.add (aux_sym_9224.aux_sym_7783.add (.const 2) .snd) h) (hΦ.1.comp h), fun α δ b _ =>
    ⟨by dsimp only; omega, by dsimp only; omega, le_add_left (d _ _ (AdjoinSimple.gen ℚ α) ?_ ?_).2,
      fun p _ ι o l => norm_le_of_ring_hom_prime_lem_3 ι (((s _).2 _).1 ((s [α, 2 * δ]).1 _ (by simp)))
        (mul_ne_zero two_ne_zero o) (by dsimp only at l; omega)⟩⟩
  · exact lift_injective _ (by rw [lift_top, lift_adjoin_simple]; rfl)
  · exact (aux_sym_9224.iff_of_ring_hom_lem_24 (algebraMap ℚ⟮α⟯ aux_sym_4014)).1 (((s _).2 _).1 ((s [α, 2 * δ]).1 α (by simp)))

theorem computable_le_lem_4 (field : computableDef_38) {β : ℕ → ℕ} (complete : numberFieldFinrankComputableDef_3 β) :
    ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → numberFieldFinrankListDef_3 R b := by
  obtain ⟨H, hH, complete⟩ := complete
  obtain ⟨R, hR, search⟩ := aux_lem_22625 (fun f => aux_lem_16820 f) field
  obtain ⟨N, hN, level⟩ := aux_lem_8729 field
  refine ⟨fun x => (List.range (x.2 + 1)).flatMap fun g => R (((x.1.1, 2 * x.1.2), N x), g, H (N x)), aux_sym_9224.aux_sym_7783.computable_of_list_lem
    (aux_sym_9224.aux_sym_7783.aux_lem_230 (aux_sym_9224.aux_sym_7783.add .snd (.const 1)))
    (h := fun (x : (aux_sym_4014 × aux_sym_4014) × ℕ) g => R (((x.1.1, 2 * x.1.2), N x), g, H (N x)))
    (hR.comp ((((aux_sym_9224.aux_sym_7783.aux_decl_90 (aux_sym_9224.aux_sym_7783.aux_decl_90 .fst)).pair (field.2.comp (.const 2) (aux_sym_9224.aux_sym_7783.snd (aux_sym_9224.aux_sym_7783.aux_decl_90 .fst)))).pair
      (hN.comp .fst)).pair (Computable.snd.pair (hH.comp (hN.comp .fst))))),
    fun b hb α δ _ deg m o i => ?_⟩
  obtain ⟨h₂, h₃, aux_sym_8326, aux_sym_7269⟩ := level α δ b
  obtain ⟨x, hx⟩ : ∃ x : 𝓞 ℚ⟮α⟯, (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : aux_sym_4014) = 2 * δ :=
    ⟨⟨⟨δ, m⟩, (isIntegral_algHom_iff (ℚ⟮α⟯.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 i⟩, rfl⟩
  refine ⟨fun y hy => ?_, fun A good => ?_⟩
  · obtain ⟨g, hg, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨k, m, c, valid, test, aux_sym_7209⟩ := (search α _ _ g _).1 y hy
    obtain ⟨A, dim, h_step_31642, -⟩ := valid.aux_lem_18434
    exact ⟨A, ⟨dim.trans_le (Nat.lt_succ_iff.1 (List.mem_range.1 hg)),
      hx ▸ (valid.aux_iff_lem_1946 h_step_31642 x).1 (hx ▸ test)⟩, aux_sym_7209 A h_step_31642⟩
  · obtain ⟨k, m, c, valid, small, h_step_31642⟩ := complete _ _ A h₂ (le_min (deg.trans (hb _ h₃)) (deg.trans h₃)) aux_sym_8326
      ⟨good.1.trans (hb _ h₃), fun w E l => good.2 w E (le_antisymm
        (hx ▸ aux_sym_3266 (E.e.comp (algebraMap ℚ⟮α⟯ aux_sym_4014)) (2 * x)) (aux_sym_7269 _ E.e o l))⟩
    obtain ⟨y, hy, aux_sym_7209⟩ := (search α (2 * δ) _ _ _).2 k m c valid
      (hx ▸ (valid.aux_iff_lem_1946 h_step_31642 x).2 (hx ▸ good.2)) small
    exact ⟨y, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hy⟩, aux_sym_7209 A h_step_31642⟩

theorem computable_exists_lem_13 (field : computableDef_38) (h : AuxNs2565.AuxNs417 ∨ aux_sym_5167.aux_sym_6953.numberFieldMatrixFinrankDef_14) (b : ℕ) :
    ∃ R, Computable R ∧ numberFieldFinrankListDef_3 R b :=
  have ⟨_, _, h, level⟩ := aux_exists_lem_469 h
  (computable_le_lem_4 field ((aux_lem_10568 h level b).of_computable_lem_36 (.const b))).imp
    fun _ k => ⟨k.1, k.2 b fun _ _ => le_rfl⟩

omit [Primcodable aux_sym_4014] in
theorem aux_lem_7879 : computableDef_128 := fun field => ⟨fun h => computable_exists_lem_13 field (.inl h), fun h =>
  (computable_le_lem_4 field ((aux_lem_3599 h).of_computable_lem_36 .id)).imp fun _ k => ⟨k.1, fun b => k.2 b fun _ l => l⟩⟩

end AuxNs4304
