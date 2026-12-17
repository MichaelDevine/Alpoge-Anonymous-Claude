import Proofs.Submodule.SubmoduleAlgHomExp
import Proofs.LocalRing.LocalRingExpIff
import Proofs.LocalRing.LocalRingFinsetCard2

noncomputable section
namespace aux_sym_5167.AuxNs99
open aux_sym_6463.V IsLocalRing AuxNs2651
open scoped WithZero

theorem AuxNs2651.aux_lem_319 {F : Type} [Field F] {v : Valuation F ℤᵐ⁰} {y : F} (aux_sym_3129 : y ≠ 0) (h1 : v y ≤ 1)
    (h2 : v y⁻¹ ≤ 1) : v y = 1 := by
  refine le_antisymm h1 ?_
  calc (1 : ℤᵐ⁰) = v y * v y⁻¹ := by rw [← map_mul, mul_inv_cancel₀ aux_sym_3129, map_one]
    _ ≤ v y * 1 := mul_le_mul_right h2 _
    _ = v y := mul_one _

theorem AuxNs2651.finish (h : AuxStruct175) {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L]
    [Algebra K L] [aux_sym_6047 K L] {W : ValuationSubring K} (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L} {m : ℕ}
    {Q : Fin m → aux_sym_360 K L} (ν : AuxNs6813 W f Q) (c : AuxNs4263 W f) {x₀ x₁ : L} (hx₀ : x₀ ∈ aux_sym_2217 c.D) (hx₁ : x₁ ∈ aux_sym_2217 c.D)
    (m₀ : ∀ V ∈ aux_decl_481 W f, x₀ ∈ V.V) (m₁ : ∀ V ∈ aux_decl_481 W f, x₁ ∈ V.V) {α β : ResidueField W} (hα : α ≠ 1)
    (hβ : β ≠ 1) {τ : ∀ V : AuxNs5 L W, aux_sym_360 (ResidueField W) V.auxDef_206 → V.auxDef_206}
    (hz : ∀ V ∈ aux_decl_481 W f, aux_sym_214 (c.E V) (spec ν V) (τ V) α β (V.aux_sym_27 x₀) (V.aux_sym_27 x₁)) :
    ∃ (η f' : L) (ν' : AuxNs6813 W f' Q),
      aux_sym_3308 _ η + c.D = (aux_sym_3308 _ f')⁻ ∧ aux_decl_481 W f' = aux_decl_481 W f ∧ ν'.N = ν.N ∧ ν'.aux_sym_6215 = ν.aux_sym_6215 ∧ ν'.AuxNs627 ∧
        ∀ V ∈ aux_decl_481 W f, V.V.valuation η = 1 ∧ (aux_sym_3308 (ResidueField W) (V.aux_sym_27 f'))⁻.degree = (c.E V).degree := by
  have hB := h.basic K L W hW
  have u0 : ∀ V ∈ aux_decl_481 W f, V.V.valuation x₀ = 1 := fun V hV => V.aux_iff_lem_786.1 (hz V hV).2.2.1
  have aux_sym_8801 : ∀ V ∈ aux_decl_481 W f, V.aux_sym_27 (x₁ / x₀) = V.aux_sym_27 x₁ / V.aux_sym_27 x₀ := fun V hV => V.aux_eq_lem_15086 (m₁ V hV) (u0 V hV)
  have mv : ∀ V ∈ aux_decl_481 W f, AuxNs3684 K V.V (x₁ / x₀) := fun V hV =>
    ((hB.2.2.1 V).2.2.1 _).2 (by rw [aux_sym_8801 V hV]; exact (hz V hV).2.2.2.2.2.2.2)
  obtain ⟨V₀, h_step_47763⟩ := (h.closure K L W hW f ν.tr).2.1
  have aux_sym_1141 : Transcendental K (x₁ / x₀) := ((hB.2.2.1 V₀).2.2.2 _ (mv V₀ h_step_47763)).1
  have x0 : x₀ ≠ 0 := fun e => aux_sym_1141 (by rw [e, div_zero]; exact isAlgebraic_zero)
  have x1 : x₁ ≠ 0 := fun e => aux_sym_1141 (by rw [e, zero_div]; exact isAlgebraic_zero)
  have un := aux_sym_112 h hW ν.tr c hx₀ hx₁ m₀ m₁ fun b hb => (hz b.1 hb).2.2.2.1 b.2
  have t0 := ((h.sections K L W hW f ν.tr).1 c).1
  have hl : ∀ U, AuxNs4698 W U → ¬ AuxNs3684 K U f → x₁ / x₀ ∈ aux_decl_367 W f U ∨ (x₁ / x₀)⁻¹ ∈ aux_decl_367 W f U := by
    intro U hU hm
    obtain ⟨a0, a1, e⟩ := un U hU hm
    have t := t0 U hU hm
    rcases e with e | e
    · left
      rw [show x₁ / x₀ = x₁ / c.t (aux_decl_367 W f U) * (x₀ / c.t (aux_decl_367 W f U))⁻¹ by field_simp]
      exact mul_mem a1 e
    · right
      rw [show (x₁ / x₀)⁻¹ = x₀ / c.t (aux_decl_367 W f U) * (x₁ / c.t (aux_decl_367 W f U))⁻¹ by field_simp]
      exact mul_mem a0 e
  have hc := aux_eq_lem_9068 h hW ν.tr aux_sym_1141 hl mv
  have gen : ∀ P : aux_sym_360 K L, P.1 x₀ = WithZero.exp (c.D P) ∨ P.1 x₁ = WithZero.exp (c.D P) := by
    intro P
    obtain ⟨hU, hS⟩ := hB.2.2.2.2 P
    obtain ⟨a0, a1, e⟩ := un _ hU (hS f).1
    have t := t0 _ hU (hS f).1
    have le := ((h.fld_2605 K L W hW f ν.tr) _ hU).2.2.1
    have key : ∀ x, x ≠ 0 → x / c.t (aux_decl_367 W f (aux_sym_4787 W P)) ∈ aux_decl_367 W f (aux_sym_4787 W P) →
        (x / c.t (aux_decl_367 W f (aux_sym_4787 W P)))⁻¹ ∈ aux_decl_367 W f (aux_sym_4787 W P) → P.1 x = WithZero.exp (c.D P) := by
      intro x hx a b
      have v := aux_lem_319 (v := P.1) (div_ne_zero hx t) (((hS _).2.1.1 (le a)).1) (((hS _).2.1.1 (le b)).1)
      rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 t)] at v
      rw [v, P.aux_eq_lem_12141 t, c.aux_sym_7162]
    exact e.imp (key x₀ x0 a0) (key x₁ x1 a1)
  refine ⟨x₀, x₁ / x₀, transfer h hW ν aux_sym_1141 hc hl, (eq_of_exp_lem_3 hx₀ hx₁ x0 x1 gen).symm, hc, rfl, rfl, ⟨?_, ?_⟩,
    fun V hV => ⟨u0 V hV, by rw [aux_sym_8801 V hV]; exact (hz V hV).2.2.2.2.2.2.1⟩⟩
  · intro b hb
    have hb' : b ∈ ν.N ∨ b ∈ Set.range ν.aux_sym_6215 := hb
    have hV : b.1 ∈ aux_decl_481 W f := by
      rcases hb' with e | ⟨j, rfl⟩
      · exact ν.on b e
      · exact ν.fld_797 j
    obtain ⟨a, ha⟩ := residue_surjective (R := W) ((1 - β) / (1 - α))
    have a0 : residue W a ≠ 0 := by
      rw [ha]; exact div_ne_zero (sub_ne_zero.2 hβ.symm) (sub_ne_zero.2 hα.symm)
    refine ⟨a, ?_, ?_⟩
    · rw [Ne, residue_eq_zero_iff, W.valuation_lt_one_iff, not_lt] at a0
      exact le_antisymm (W.valuation_le_one a) a0
    · rw [b.1.aux_eq_lem_5028 (mv _ hV).1 ((b.1.above _).2 a.2), aux_sym_8801 _ hV, b.1.aux_sym_4371, ha]
      exact ((hz b.1 hV).2.2.2.2.1 b.2 ((aux_iff_lem_723 ν).2 hb')).2.2
  · intro b hb
    rw [hc] at hb
    rw [aux_sym_8801 _ hb]
    exact (hz b.1 hb).2.2.2.2.2.1 b.2

theorem aux_lem_17710 (h : AuxStruct175) : aux_decl_755 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν c hc
  classical
  have hB := h.basic K L W hW
  haveI := hB.1
  haveI := hB.2.1
  have aux_sym_446 := h.closure K L W hW f ν.tr
  let τ : ∀ V : AuxNs5 L W, aux_sym_360 (ResidueField W) V.auxDef_206 → V.auxDef_206 := fun V P => V.aux_sym_27 (c.t (AuxNs364.aux_decl_367 ⟨V, P⟩ f))
  have hτ : ∀ V ∈ aux_decl_481 W f, ∀ P, P.1 (τ V P) = WithZero.exp (c.E V P) := fun V hV P => by
    rw [P.aux_eq_lem_12141 (V.aux_iff_lem_786.2 (c.unit ⟨V, P⟩ hV)), c.closed ⟨V, P⟩ hV]
  have st : ∀ V : AuxNs5 L W, ∃ T : Finset (ResidueField W), V ∈ aux_decl_481 W f → ∀ α β, α ∉ T → β ∉ T → α ≠ β →
      α ≠ 1 → β ≠ 1 → ∃ z₀ z₁, aux_sym_214 (c.E V) (spec ν V) (τ V) α β z₀ z₁ := fun V => by
    by_cases hV : V ∈ aux_decl_481 W f
    · haveI := (hB.2.2.1 V).1
      have e1 := card_le_lem_238 ν V
      have e2 := hc V hV
      simp only [AuxNs5.g] at e2
      obtain ⟨T, hT⟩ := aux_decl_831 h.aux_sym_5969 h.aux_sym_1956 (E := c.E V) (S := spec ν V) (τ := τ V) (fun P _ => hτ V hV P)
        (by omega)
      exact ⟨T, fun _ => hT⟩
    · exact ⟨∅, fun h => absurd h hV⟩
  choose T hT using st
  obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset (insert 1 (aux_sym_446.1.toFinset.biUnion T))
  obtain ⟨β, hβ⟩ := Infinite.exists_notMem_finset (insert α (insert 1 (aux_sym_446.1.toFinset.biUnion T)))
  simp only [Finset.mem_insert, Finset.mem_biUnion, Set.Finite.mem_toFinset, not_or, not_exists, not_and] at hα hβ
  have fin : ∀ V : AuxNs5 L W, ∃ z : V.auxDef_206 × V.auxDef_206, V ∈ aux_decl_481 W f → aux_sym_214 (c.E V) (spec ν V) (τ V) α β z.1 z.2 :=
    fun V => by
      by_cases hV : V ∈ aux_decl_481 W f
      · obtain ⟨z₀, z₁, hz⟩ := hT V hV α β (hα.2 V hV) (hβ.2.2 V hV) (Ne.symm hβ.1) hα.1 hβ.2.1
        exact ⟨(z₀, z₁), fun _ => hz⟩
      · exact ⟨(0, 0), fun h => absurd h hV⟩
  choose z hz using fin
  have hlift := h.lift K L W hW f m Q ν c ∅ (by simp) (by simp) fun V hV _ => by
    have e2 := hc V hV
    have : ν.aux_decl_114 V ≤ ν.aux_sym_2069 V := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have : 0 ≤ ν.aux_decl_114 V := Nat.cast_nonneg _
    omega
  have glue : ∀ (s : ∀ V : AuxNs5 L W, V.auxDef_206) (a : ResidueField W), (∀ V ∈ aux_decl_481 W f, s V ∈ aux_sym_2217 (c.E V)) →
      (∀ V ∈ aux_decl_481 W f, ∀ P ∈ spec ν V, P.ev (s V / τ V P) = a) → c.auxDef_9412 s := by
    intro s a hs ha
    refine ⟨hs, fun b b' hb hb' e => ?_⟩
    by_cases h_step_51704 : b = b'
    · subst h_step_51704; rfl
    · have ex := (h.exact K L W hW f m Q ν).2.1
      have n1 := (ex b b' hb hb' e h_step_51704).1
      have aux_sym_6544 := (ex b' b hb' hb e.symm (Ne.symm h_step_51704)).1
      exact (ha b.1 hb b.2 ((aux_iff_lem_723 ν).2 (.inl n1))).trans (ha b'.1 hb' b'.2 ((aux_iff_lem_723 ν).2 (.inl aux_sym_6544))).symm
  obtain ⟨x₀, hx₀, h_step_30450⟩ := hlift (fun V => (z V).1) (glue _ (1 - α) (fun V hV => (hz V hV).1)
    fun V hV P hP => ((hz V hV).2.2.2.2.1 P hP).1)
  obtain ⟨x₁, hx₁, h_step_4228⟩ := hlift (fun V => (z V).2) (glue _ (1 - β) (fun V hV => (hz V hV).2.1)
    fun V hV P hP => ((hz V hV).2.2.2.2.1 P hP).2.1)
  refine finish h hW ν c hx₀ hx₁ (fun V hV => (h_step_30450 V hV).1) (fun V hV => (h_step_4228 V hV).1) hα.1 hβ.2.1 (τ := τ)
    fun V hV => ?_
  rw [(h_step_30450 V hV).2, (h_step_4228 V hV).2]
  exact hz V hV

end aux_sym_5167.AuxNs99
