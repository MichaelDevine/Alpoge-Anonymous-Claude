import Proofs.IntermediateField.IntermediateFieldValuationPoly34
import Proofs.General.AuxDefs39

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs4943
open aux_sym_6463.V IsLocalRing Polynomial IntermediateField Module Filter
open scoped Classical Polynomial.Bivariate

variable {K : Type} [Field K]

def aux_sym_3679 (A : Subring K) : Filter (ValuationSubring K) where
  sets := {S | ∃ σ ∈ A, σ ≠ 0 ∧ ∀ W : ValuationSubring K, A ≤ W.toSubring → (∀ q : ℚ, (q : K) ∈ W) → σ⁻¹ ∈ W → W ∈ S}
  univ_sets := ⟨1, one_mem _, one_ne_zero, fun _ _ _ _ => trivial⟩
  sets_of_superset := fun ⟨σ, h, h0, H⟩ e => ⟨σ, h, h0, fun W a b c => e (H W a b c)⟩
  inter_sets := fun ⟨σ, h, h0, H⟩ ⟨σ', h', h_step_51736, H'⟩ => ⟨σ * σ', mul_mem h h', mul_ne_zero h0 h_step_51736, fun W a b c =>
    ⟨H W a b (by convert mul_mem (show σ' ∈ W from a h') c using 1; field_simp),
      H' W a b (by convert mul_mem (show σ ∈ W from a h) c using 1; field_simp)⟩⟩

structure aux_sym_142 (𝓕 : Filter (ValuationSubring K)) : Prop where
  mem : ∀ a, ∀ᶠ W in 𝓕, a ∈ W
  rat : ∀ᶠ W in 𝓕, ∀ q : ℚ, (q : K) ∈ W

theorem of_subring_lem_2 (A : Subring K) [Algebra.IsAlgebraic A K] : aux_sym_142 (aux_sym_3679 A) := by
  refine ⟨fun a => ?_, 1, one_mem _, one_ne_zero, fun _ _ h _ => h⟩
  obtain ⟨p, h0, h⟩ := Algebra.IsAlgebraic.isAlgebraic (R := A) a
  have i : Function.Injective (algebraMap A K) := Subtype.val_injective
  refine ⟨p.leadingCoeff, Subtype.property _, by simpa using h0, fun W hA _ hσ => ?_⟩
  refine aux_lem_14276 W ((Polynomial.map_ne_zero_iff i).2 h0) (fun n => ?_) ?_ (by rw [eval_map_algebraMap, h])
  · rw [coeff_map]; exact hA (Subtype.property _)
  · rwa [leadingCoeff_map_of_injective i]

variable {𝓕 : Filter (ValuationSubring K)} (F : aux_sym_142 𝓕)
include F

theorem aux_sym_142.coeff (p : K[X]) : ∀ᶠ W in 𝓕, ∀ i, p.coeff i ∈ W := by
  filter_upwards [(eventually_all_finset p.support).2 fun i _ => F.mem (p.coeff i)] with W h i
  by_cases e : p.coeff i = 0
  · rw [e]; exact zero_mem _
  · exact h i (Polynomial.mem_support_iff.2 e)

theorem aux_sym_142.eventually_coeff_mem_of_poly_lem (p : K[X][Y]) : ∀ᶠ W in 𝓕, ∀ i j, (p.coeff i).coeff j ∈ W := by
  filter_upwards [(eventually_all_finset p.support).2 fun i _ => F.coeff (p.coeff i)] with W h i j
  by_cases e : p.coeff i = 0
  · rw [e]; exact zero_mem _
  · exact h i (Polynomial.mem_support_iff.2 e) j

theorem aux_sym_142.aux_sym_172 {n : ℕ} (ρ : Fin n → K) (j : Fin n) : ∀ᶠ W in 𝓕, aux_sym_172 ρ j ≤ W.toSubring := by
  filter_upwards [F.rat, eventually_all.2 fun i => F.mem (ρ i / ρ j)] with W h h'
  refine Subring.closure_le.2 ?_
  rintro _ (⟨q, rfl⟩ | ⟨i, rfl⟩)
  exacts [h q, h' i]

variable {L : Type} [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [aux_sym_6047 K L] (h : AuxStruct172) {f x : L}
include h

theorem aux_sym_142.comp (hf : Transcendental K f) (z : L) : ∀ᶠ W in 𝓕, ∀ V ∈ aux_decl_481 W f, z ∈ V.V := by
  obtain ⟨H, h0, r⟩ := aux_ne_zero_lem_520 hf z
  have i : Function.Injective (aeval f : K[X] →ₐ[K] L).toRingHom := transcendental_iff_injective.1 hf
  have aux_sym_7933 : H.leadingCoeff ≠ 0 := by simpa using h0
  filter_upwards [F.rat, F.eventually_coeff_mem_of_poly_lem H, F.mem H.leadingCoeff.leadingCoeff⁻¹] with W hq hc hl V hV
  obtain ⟨-, v, -, g⟩ := (h.basic K L W hq).2.2.1 V
  have g := (g f hV).2
  refine aux_lem_14276 V.V ((Polynomial.map_ne_zero_iff i).2 h0) (fun n => ?_) ?_ (by rw [← poly_alg_hom_eq_lem_40, r])
  · rw [coeff_map]; exact (g _).2 (hc n)
  rw [leadingCoeff_map_of_injective i]
  change (aeval f H.leadingCoeff)⁻¹ ∈ V.V
  obtain ⟨a, e⟩ := v (aeval f H.leadingCoeff)
  have : aeval f (C a⁻¹ * H.leadingCoeff) ∈ V.V := by
    rw [← V.V.valuation_le_one_iff, map_mul, map_mul, e, aeval_C, map_inv₀, map_inv₀]
    exact inv_mul_le_one_of_le₀ le_rfl zero_le
  have := mul_mem ((g _).1 this H.leadingCoeff.natDegree) hl
  rw [coeff_C_mul, coeff_natDegree, mul_inv_cancel_right₀ (by simpa using aux_sym_7933), ← V.above a⁻¹,
    ← V.V.valuation_le_one_iff, map_inv₀, map_inv₀, ← e, ← map_inv₀, V.V.valuation_le_one_iff] at this
  exact this

theorem aux_sym_142.eventually_subset_lem (hf : Transcendental K f) (hx : Transcendental K x) : ∀ᶠ W in 𝓕, aux_decl_481 W f ⊆ aux_decl_481 W x := by
  have := aux_lem_9664 hf
  obtain ⟨d, hd⟩ := derivation_eq_lem_39 hf
  have d0 : d ≠ 0 := fun e => by simp [e] at hd
  filter_upwards [F.rat, F.comp h hf x, F.comp h hf (d x)⁻¹] with W hq h1 h2 V hV
  obtain ⟨c, -, b, -⟩ := h.basic K L W hq
  obtain ⟨_, -, b, -⟩ := b V
  obtain ⟨-, -, δ, -, e⟩ := h.derive K L W hq d d0 V f hV
  obtain ⟨m, e⟩ := e x (h1 V hV)
  rw [hd, div_one] at m e
  refine (b x).2 (alg_hom_iff_lem_7.2 fun ⟨a, ha⟩ => ?_)
  have := V.aux_sym_6601 m (h2 V hV)
  rw [mul_inv_cancel₀ (aux_ne_zero_lem_975 d0 hx), V.aux_lem_22769, e, ← ha, δ.map_algebraMap, zero_mul] at this
  exact one_ne_zero this

theorem aux_sym_142.aux_decl_367 (hf : Transcendental K f) (Q : aux_sym_360 K L) (hx : Q.1 x ≤ 1) : ∀ᶠ W in 𝓕, x ∈ aux_decl_367 W f (aux_sym_4787 W Q) := by
  obtain ⟨φ, m, tr, hφ⟩ : ∃ φ ∈ ({f, f⁻¹} : Set L), Transcendental K φ ∧ Q.1 φ ≤ 1 := by
    rcases le_total (Q.1 f) 1 with e | e
    · exact ⟨f, by simp, hf, e⟩
    · exact ⟨f⁻¹, by simp, aux_lem_23535 hf, by rw [map_inv₀]; exact inv_le_one_of_one_le₀ e⟩
  obtain ⟨w, hw, H⟩ := aux_lem_29426 tr Q hφ hx
  filter_upwards [F.rat, F.comp h tr w, F.comp h tr (w * x), F.mem (Q.ev φ), F.mem (Q.ev w), F.mem (Q.ev w⁻¹)]
    with W hq h1 h2 h3 h4 h5
  obtain ⟨-, -, -, c1, c2, -⟩ := h.closure K L W hq φ tr
  have s := fun z => (((h.basic K L W hq).2.2.2.2 Q).2 z).2.1
  refine Subring.subset_closure ⟨φ, m, (s φ).2 ⟨hφ, h3⟩, w, (c2 _).2 ⟨(c1 _).2 fun P e => (H P e).1, h1⟩, ?_,
    (c2 _).2 ⟨(c1 _).2 fun P e => (H P e).2, h2⟩⟩
  have aux_sym_6643 : w ≠ 0 := fun e => by simp [e] at hw
  have a := ((aux_sym_4787 W Q).valuation_le_one_iff _).2 ((s w⁻¹).2 ⟨by simp [hw], h5⟩)
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 aux_sym_6643)] at a
  exact (((aux_sym_4787 W Q).valuation_le_one_iff _).2 ((s w).2 ⟨hw.le, h4⟩)).antisymm a

end aux_sym_5167.AuxNs99.AuxNs4943
