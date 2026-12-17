import Proofs.NumberField.NumberFieldComputableFinset
import Proofs.General.AuxDefs40

namespace aux_sym_5167.AuxNs2369
open aux_sym_7962 aux_sym_3096 aux_sym_6463.V Module NumberField IsDedekindDomain IntermediateField Filter

def AuxNs68 (A : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F)
  (S : Finset (HeightOneSpectrum (𝓞 F))), 2 ≤ C.aux_sym_2928 → C.finsetDef_191 S →
    AuxNs5508 F C.field (8 * C.aux_sym_2928 - 8) (A (C.aux_sym_2928 + finrank ℚ F) * conductorSize_2 F S)

theorem aux_lem_4663 {k L : Type} [Field k] [Field L] [Algebra k L] {g : ℕ} (h : auxDef_11259 k L g) : aux_sym_6047 k L :=
  ⟨h.1.imp fun φ hφ => ⟨(h.2 φ hφ).1, (h.2 φ hφ).2.1⟩⟩

theorem aux_eq_lem_16449 (aux_sym_8325 : finrankLinearMapDef_2) {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] {g : ℕ}
    (h : auxDef_11259 k L g) : aux_sym_6463.V.aux_sym_2928 k L = g := by
  have := aux_lem_4663 h
  obtain ⟨φ, hφ⟩ := h.1
  obtain ⟨tr, fin, ev⟩ := h.2 φ hφ
  obtain ⟨N, hN⟩ := aux_lem_13607 (k := k) (F := L)
  obtain ⟨m, hm, aux_sym_7269⟩ := (ev.and (eventually_ge_atTop N.toNat)).exists
  have ne : φ ≠ 0 := fun e => tr (e ▸ isAlgebraic_zero)
  have deg : (m • (aux_sym_3308 k φ)⁻).degree = (m * finrank k⟮φ⟯ L : ℕ) := by simp [finrank_eq_lem_58 tr]
  have key (P : aux_sym_360 k L) (f : L) : P.1.valuationSubring.valuation f ≤ max 1 (P.1.valuationSubring.valuation φ) ^ m ↔
      P.1 f ≤ WithZero.exp ((m • (aux_sym_3308 k φ)⁻) P) := by
    have e := Valuation.isEquiv_valuation_valuationSubring P.1
    have d : (aux_sym_3308 k φ)⁻ P = max (-P.aux_sym_61 φ) 0 := by simp [negPart_def, aux_eq_lem_1001]
    rw [Finsupp.smul_apply, d]
    rcases le_total 0 (P.aux_sym_61 φ) with o | o
    · rw [max_eq_left (e.le_one_iff_le_one.1 ((P.aux_lem_29087 φ).1 o)), max_eq_right (neg_nonpos.2 o), one_pow,
        ← e.le_one_iff_le_one, smul_zero, WithZero.exp_zero]
    · have : 1 ≤ P.1 φ := by rw [P.aux_eq_lem_12141 ne, ← WithZero.exp_zero, WithZero.exp_le_exp]; exact neg_nonneg.2 o
      rw [max_eq_right (e.one_le_iff_one_le.1 this), max_eq_left (neg_nonneg.2 o), ← map_pow, ← e, map_pow, P.aux_eq_lem_12141 ne,
        WithZero.exp_nsmul]
  have eq : aux_sym_1962 k φ m = aux_sym_2217 (m • (aux_sym_3308 k φ)⁻) := by
    ext f
    rw [(aux_sym_8325 k L ⟨φ, tr, fin⟩ φ tr).2.2.2.1, exp_iff_lem_10]
    refine ⟨fun a P => (key P f).1 (a _ fun c => (P.aux_lem_29087 _).1 (P.alg_hom_eq_zero_lem_20 c).ge), fun a W hW => ?_⟩
    by_cases top : W = ⊤
    · exact ((W.valuation_le_one_iff f).2 (top ▸ trivial)).trans (one_le_pow₀ (le_max_left _ _))
    obtain ⟨P, hP⟩ := aux_lem_11728 W top hW
    obtain rfl : W = P.1.valuationSubring := by ext; exact hP _
    exact (key P f).2 (a P)
  have pos : 0 < finrank k⟮φ⟯ L := finrank_pos
  have := hN (m • (aux_sym_3308 k φ)⁻) (by rw [deg]; have := Nat.le_mul_of_pos_right m pos; omega)
  rw [deg, aux_sym_284, ← eq] at this
  omega

theorem aux_sym_8946.aux_decl_135 (T : aux_sym_8946) {F : Type} [Field F] [NumberField F] (C : AuxNs2369 F) : ∃ (L : Type) (_ : Field L)
    (_ : Algebra C.field L) (_ : Algebra (AlgebraicClosure F) L) (_ : Algebra F L) (_ : IsScalarTower F C.field L)
    (_ : IsScalarTower F (AlgebraicClosure F) L), Algebra.IsPushout F C.field (AlgebraicClosure F) L ∧
      aux_sym_6047 (AlgebraicClosure F) L ∧ aux_sym_6463.V.aux_sym_2928 (AlgebraicClosure F) L = C.aux_sym_2928 ∧ ∀ l : HeightOneSpectrum (𝓞 F),
        C.schemeDef_3 (l.valuation F).valuationSubring → auxDef_2097 C.field (AlgebraicClosure F) L l := by
  obtain ⟨fn, -, gen, -⟩ := T.aux_sym_4681 F C
  obtain ⟨L, _, _, _, _, _, _, top⟩ := T.aux_sym_10763 F C.field (AlgebraicClosure F)
  have up := T.fld_1025 F C.field _ L fn inferInstance top _ gen
  refine ⟨L, _, _, _, _, ‹_›, ‹_›, (T.fld_39 F C.field _ L fn inferInstance top).1, aux_lem_4663 up,
    aux_eq_lem_16449 T.standard up, fun l good => ?_⟩
  obtain ⟨aux_sym_1352, aux_sym_1288, _, _, _, _, W, ρ, τ, x, aux_sym_1139, aux_sym_1402, const, base, low, ⟨y, hy⟩, tr, deg, span⟩ :=
    T.fld_1026 F C.field _ L _ _ top gen ((T.aux_sym_10274 F C _ _ (T.aux_sym_1532 F l)).1 good)
  let R : AuxNs353 (AlgebraicClosure F) L aux_sym_1352 aux_sym_1288 := ⟨W, ρ, τ, aux_sym_1139, (T.aux_sym_7432 L aux_sym_1288 W ρ ⊤ aux_sym_1139).1, aux_sym_1402, const⟩
  have res (f : W) : R.aux_sym_269 f = ρ f := AuxNs353.aux_eq_lem_8651 (R := R) f
  refine ⟨aux_sym_1352, aux_sym_1288, _, _, _, ‹_›, aux_lem_4663 low, R, fun a => (base a).trans (T.aux_sym_1532 F l a).symm,
    ⟨y, hy ▸ ⟨x.2, (res x).symm ▸ tr, (res x).symm ▸ deg⟩⟩,
    (aux_eq_lem_16449 T.standard up).trans (aux_eq_lem_16449 T.standard low).symm, top_unique (span.ge.trans ?_)⟩
  refine adjoin.mono _ _ _ ?_
  rintro _ ⟨f, ⟨a, ha⟩, rfl⟩
  exact ⟨a, (congrArg R.aux_sym_269 ha).trans (res f)⟩

theorem aux_lem_22101 (T : aux_sym_8946) {A : ℕ → ℕ} (h : ∀ g d, 2 ≤ g → numberFieldFinrankFinsetDef_22 g d (A (g + d))) : AuxNs68 A := by
  intro F _ _ C S two good
  obtain ⟨L, _, _, _, _, _, _, push, fn, gen, red⟩ := T.aux_decl_135 C
  exact h _ _ two F rfl _ L push fn gen S fun l hl => red l (good l hl)

theorem aux_lem_30400 (T : aux_sym_8946) (h : numberFieldMvpolyIdealDef_15) : numberFieldFinsetDef_15 := by
  intro F _ _ S g two
  obtain ⟨B, hB⟩ := h F g S two
  obtain ⟨n, C, -, hC⟩ := T.classes F B fun G => FractionRing (MvPolynomial (Fin 2) F ⧸ Ideal.span {G.1})
  refine ⟨n, C, fun C' gen good => ?_⟩
  obtain ⟨L, _, _, _, _, _, _, push, fn, aux_sym_10436, red⟩ := T.aux_decl_135 C'
  obtain ⟨G, mem, -, e⟩ := hB _ L push fn (aux_sym_10436.trans gen) fun l hl => red l (good l hl)
  exact hC C' ⟨G, mem⟩ e

end aux_sym_5167.AuxNs2369
