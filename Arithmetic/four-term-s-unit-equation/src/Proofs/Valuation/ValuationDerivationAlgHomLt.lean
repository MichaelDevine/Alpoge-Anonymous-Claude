import Proofs.Valuation.ValuationDerivationAlgHomLe6
import Proofs.Valuation.ValuationDerivationPolyLe10

noncomputable section
namespace aux_sym_5167.AuxNs1900.AuxNs406
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.AuxNs1900 aux_sym_5167.AuxNs1900.aux_sym_7915 aux_sym_5167.AuxNs1900.aux_sym_5576 aux_sym_5167.AuxNs1900.aux_sym_3200 aux_sym_5167.AuxNs1900.aux_sym_3252

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {aux_sym_10853 : (F → F) → Set F}
  {C : Complex 2 K F D base aux_sym_10853} {aux_sym_7938 : (F → F) → F} {t : F} {k : ℕ} {θ : ℝ}

theorem aux_lt_lem_770 (hN : ∀ x, norm_aux K (C.S x).aux_sym_6643) (hF : AuxStruct302 C aux_sym_7938 t k θ) (hθ : θ < 0) (aux_sym_9449 : t ≠ 0)
    {m : F} (hm : m = 1 ∨ m = t) {z : C.V} {d : (C.S z).Dir}
    (hI : (C.S z).w d m = max 1 ((C.S z).w d t)) (hz : ¬ complexDef_615 C t z ∨ aux_sym_6360 ((C.S z).aux_sym_6643 t) = 0) (d' : (C.S z).Dir) :
    (C.S z).aux_sym_6643 ((aux_sym_7938 ((C.S z).δ d') - aux_sym_7938 (C.S z).δ0) / m ^ k) < 1 := by
  by_cases h0 : aux_sym_7938 ((C.S z).δ d') - aux_sym_7938 (C.S z).δ0 = 0
  · rw [h0, zero_div, map_zero]; exact zero_lt_one
  have cl := hF.cl z d'
  rcases cl with c | c
  · exact absurd ((Valuation.zero_iff _).1 c) h0
  have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, aux_sym_9449]
  have n := (Valuation.ne_zero_iff (C.S z).aux_sym_6643).2 (div_ne_zero h0 (pow_ne_zero k m0))
  refine aux_lt_lem_754 n ?_
  rcases hz with hz | hz
  · rw [(aux_sym_16 C hN k aux_sym_9449 h0 hm hz hI).1]; unfold aux_decl_26; linarith
  · have aux_sym_5630 : (C.S z).aux_sym_6643 t ≠ 0 := (Valuation.ne_zero_iff _).2 aux_sym_9449
    have lm : aux_sym_6360 ((C.S z).aux_sym_6643 m) = 0 := by
      rcases hm with rfl | rfl
      · rw [map_one, aux_sym_1385]
      · exact hz
    rw [eq_of_valuation_lem_66 k ((Valuation.ne_zero_iff _).2 h0) ((Valuation.ne_zero_iff _).2 m0)]
    rw [hz, max_self, mul_zero, add_zero] at c
    rw [lm, mul_zero, sub_zero]; linarith

theorem lt_of_valuation_lem_108 {w : Valuation F Γ} {a b : F} (ha : w a < 1) (hb : w b < 1) : w (a - b) < 1 :=
  lt_of_le_of_lt (w.map_sub a b) (max_lt ha hb)
theorem lt_of_valuation_lem_93 {w : Valuation F Γ} {a b : F} (ha : w a < 1) (hb : w b < 1) : w (a + b) < 1 :=
  lt_of_le_of_lt (w.map_add a b) (max_lt ha hb)

theorem lt_of_norm_lem_5 (hN : ∀ x, norm_aux K (C.S x).aux_sym_6643) (hF : AuxStruct302 C aux_sym_7938 t k θ) (hθ : θ < 0) (aux_sym_9449 : t ≠ 0) (aux_sym_8993 : t ∈ base)
    {m : F} (hm : m = 1 ∨ m = t) (h_step_17829 : ∀ δ, aux_sym_7938 δ / m ^ k ∈ aux_sym_10853 δ) (hb : ∀ z, aux_sym_5168 C aux_sym_7938 t k θ z ≤ 0)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ aux_sym_10853 ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1)
    {c : K} (hc : ‖c‖ ≤ 1) {e1 e2 : Σ x, (C.S x).Dir} (hs : AuxNs57 C t e1 e2)
    (hI : (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t))
    (aux_sym_6589 : (C.S e1.1).w e1.2 (aux_sym_7938 ((C.S e1.1).δ e1.2) / m ^ k - ι c) < 1) :
    (C.S e2.1).w e2.2 (aux_sym_7938 ((C.S e2.1).δ e2.2) / m ^ k - ι c) < 1 := by
  cases hs with
  | edge he =>
    have h_step_18751 : (C.S e1.1).δ e1.2 = (C.S e2.1).δ e2.2 := (C.edge _ _ he).1
    rw [← h_step_18751]
    refine hlast _ _ he _ (h_step_17829 _) c ?_ aux_sym_6589
    rw [show aux_sym_7938 ((C.S e1.1).δ e1.2) / m ^ k = (aux_sym_7938 ((C.S e1.1).δ e1.2) / m ^ k - ι c) + ι c by ring]
    exact (Valuation.map_add _ _ _).trans (max_le aux_sym_6589.le (aux_le_lem_15 _ (hN _) hc _))
  | @aux_sym_7863 z d d' hz =>
    dsimp only at hI aux_sym_6589 ⊢
    have small : ∀ d1 d2, (C.S z).w d2 ((aux_sym_7938 ((C.S z).δ d1) - aux_sym_7938 (C.S z).δ0) / m ^ k) < 1 := fun d1 d2 =>
      aux_lt_lem_684 (S := C.S z) d2 (aux_lt_lem_770 hN hF hθ aux_sym_9449 hm hI (Or.inl hz) d1)
    have h_step_8192 : (C.S z).w d (aux_sym_7938 (C.S z).δ0 / m ^ k - ι c) < 1 := by
      rw [show aux_sym_7938 (C.S z).δ0 / m ^ k - ι c = (aux_sym_7938 ((C.S z).δ d) / m ^ k - ι c) -
        (aux_sym_7938 ((C.S z).δ d) - aux_sym_7938 (C.S z).δ0) / m ^ k by ring]
      exact lt_of_valuation_lem_108 aux_sym_6589 (small d d)
    have key : ∀ d2, (C.S z).w d2 (aux_sym_7938 (C.S z).δ0 / m ^ k - ι c) < 1 := by
      by_cases aux_sym_6713 : aux_sym_7938 (C.S z).δ0 = 0
      · rw [aux_sym_6713, zero_div, zero_sub, Valuation.map_neg] at h_step_8192
        intro d2; rw [aux_sym_6713, zero_div, zero_sub, Valuation.map_neg]; exact aux_sym_3768 _ h_step_8192 d2
      have sh := aux_sym_16 C hN k aux_sym_9449 aux_sym_6713 hm hz hI
      have hp : aux_decl_26 (C.S z) (aux_sym_7938 (C.S z).δ0) t k ≤ 0 := by
        have := hb z; unfold aux_sym_5168 at this; rwa [if_neg aux_sym_6713] at this
      have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, aux_sym_9449]
      have aux_sym_521 : ∀ (v : Valuation F Γ), v (aux_sym_7938 (C.S z).δ0 / m ^ k) ≠ 0 := fun v =>
        (Valuation.ne_zero_iff _).2 (div_ne_zero aux_sym_6713 (pow_ne_zero _ m0))
      rcases hp.lt_or_eq with hp | hp
      · have aux_sym_1323 : (C.S z).aux_sym_6643 (aux_sym_7938 (C.S z).δ0 / m ^ k) < 1 := aux_lt_lem_754 (aux_sym_521 _) (by rw [sh.1]; exact hp)
        have cd : (C.S z).w d (ι c) < 1 := by
          rw [show ι c = aux_sym_7938 (C.S z).δ0 / m ^ k - (aux_sym_7938 (C.S z).δ0 / m ^ k - ι c) by ring]
          exact lt_of_valuation_lem_108 (aux_lt_lem_684 (S := C.S z) d aux_sym_1323) h_step_8192
        exact fun d2 => lt_of_valuation_lem_108 (aux_lt_lem_684 (S := C.S z) d2 aux_sym_1323) (aux_sym_3768 _ cd d2)
      · have hns : ¬ ((C.S z).aux_sym_6643 t = 1 ∧ ∀ c : K, ¬ (C.S z).aux_sym_6643 (t - ι c) < 1) := fun ⟨a, b⟩ =>
          hz (aux_lem_11373 _ (hN z) a b)
        have aux_sym_10493 : aux_sym_6360 ((C.S z).aux_sym_6643 t) = 0 → ∀ d, aux_sym_9748 ((C.S z).w d t) = 0 := fun h0 d => by
          rw [flat (C.S z) aux_sym_9449 hns h0 d, aux_lem_10182]
        have aux_sym_403 : aux_sym_5168 C aux_sym_7938 t k θ z = 0 := by unfold aux_sym_5168; rw [if_neg aux_sym_6713, hp]
        have zero := (aux_eq_zero_lem_627 hF aux_sym_9449 aux_sym_8993 aux_sym_10493 (by rw [aux_sym_403]; exact hθ) (fun z' => by rw [aux_sym_403]; exact hb z')).1
        obtain ⟨c', hc'⟩ := (C.S z).regular (aux_sym_7938 (C.S z).δ0 / m ^ k) fun d'' =>
          aux_le_lem_3676 (aux_sym_521 _) (by rw [(C.S z).size, sh.1, hp]) (by rw [sh.2 d'', zero d''])
        have cd : (C.S z).w d (ι c' - ι c) < 1 := by
          rw [show ι c' - ι c = (aux_sym_7938 (C.S z).δ0 / m ^ k - ι c) - (aux_sym_7938 (C.S z).δ0 / m ^ k - ι c') by ring]
          exact lt_of_valuation_lem_108 h_step_8192 (aux_lt_lem_684 (S := C.S z) d hc')
        rw [← map_sub] at cd
        intro d2
        rw [show aux_sym_7938 (C.S z).δ0 / m ^ k - ι c = (aux_sym_7938 (C.S z).δ0 / m ^ k - ι c') + ι (c' - c) by rw [map_sub]; ring]
        exact lt_of_valuation_lem_93 (aux_lt_lem_684 (S := C.S z) d2 hc') (aux_sym_3768 _ cd d2)
    rw [show aux_sym_7938 ((C.S z).δ d') / m ^ k - ι c = (aux_sym_7938 (C.S z).δ0 / m ^ k - ι c) +
      (aux_sym_7938 ((C.S z).δ d') - aux_sym_7938 (C.S z).δ0) / m ^ k by ring]
    exact lt_of_valuation_lem_93 (key d') (small d' d')

theorem aux_lem_11266 (hN : ∀ x, norm_aux K (C.S x).aux_sym_6643) (hc : ∀ x, aux_sym_6426.auxDef_7427 (C.S x) ∅)
    (hcov : ∀ w ∈ AuxNs417 K t, ∃ x, (C.S x).aux_sym_6643.IsEquiv w) (x0 : {x // complexDef_615 C t x})
    (hF : AuxStruct302 C aux_sym_7938 t k θ) (hθ : θ < 0) (aux_sym_9449 : t ≠ 0) (aux_sym_8993 : t ∈ base)
    (aux_sym_9572 : ∀ δ, aux_sym_7938 δ / 1 ^ k ∈ aux_sym_10853 δ) (h_step_23726 : ∀ δ, aux_sym_7938 δ / t ^ k ∈ aux_sym_10853 δ) (hb : ∀ z, aux_sym_5168 C aux_sym_7938 t k θ z ≤ 0)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ aux_sym_10853 ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1) :
    (aux_sym_7915.aux_sym_288 hc hcov x0).aux_sym_8606 k fun x => aux_sym_7938 (C.S x.1).δ0 := by
  refine ⟨fun x d => aux_le_lem_9848 hF hθ aux_sym_9449 aux_sym_8993 hb x.2 d, fun e e' he m hm hI => ?_⟩
  have hm' : m = 1 ∨ m = t := by simpa using hm
  have h_step_17829 : ∀ δ, aux_sym_7938 δ / m ^ k ∈ aux_sym_10853 δ := by rcases hm' with rfl | rfl; exacts [aux_sym_9572, h_step_23726]
  have h_step_23329 : ∀ δ, t ∈ aux_sym_10853 δ ∧ t⁻¹ ∈ aux_sym_10853 δ := fun δ => ⟨(hF.tm δ).2.1, (hF.tm δ).2.2⟩
  obtain ⟨x, d⟩ := e
  obtain ⟨x', d'⟩ := e'
  change (C.S x.1).w d m = max 1 ((C.S x.1).w d t) at hI
  change Relation.TransGen (AuxNs57 C t) ⟨x.1, d⟩ ⟨x'.1, d'⟩ at he
  change (C.S x'.1).w d' m = max 1 ((C.S x'.1).w d' t) ∧ ∃ c : K,
    (C.S x.1).w d (aux_sym_7938 (C.S x.1).δ0 / m ^ k - ι c) < 1 ∧ (C.S x'.1).w d' (aux_sym_7938 (C.S x'.1).δ0 / m ^ k - ι c) < 1
  have m0 : m ≠ 0 := by rcases hm' with rfl | rfl; exacts [one_ne_zero, aux_sym_9449]
  have aux_sym_6281 : (C.S x.1).w d m ≠ 0 := (Valuation.ne_zero_iff _).2 m0
  have start : (C.S x.1).w d (aux_sym_7938 (C.S x.1).δ0 / m ^ k) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 aux_sym_6281) _), hI]
    exact aux_le_lem_9848 hF hθ aux_sym_9449 aux_sym_8993 hb x.2 d
  obtain ⟨c, h_step_8070⟩ := (C.S x.1).value d _ start
  have hc1 : ‖c‖ ≤ 1 := by
    refine norm_le_lem_297 _ (hN _) (d := d) ?_
    rw [show ι c = aux_sym_7938 (C.S x.1).δ0 / m ^ k - (aux_sym_7938 (C.S x.1).δ0 / m ^ k - ι c) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le start h_step_8070.le)
  have aux_sym_7933 : ∀ y : {x // complexDef_615 C t x}, aux_sym_6360 ((C.S y.1).aux_sym_6643 t) = 0 := fun y => by rw [eq_of_valuation_lem_453 y.2, aux_sym_1385]
  refine ⟨?_, c, h_step_8070, ?_⟩
  · exact aux_lem_7566 (fun a b h hh => aux_eq_lem_416 C hN aux_sym_9449 h_step_23329 hm' h hh) he hI
  · have P : ∀ a b : Σ x, (C.S x).Dir, AuxNs57 C t a b →
        ((C.S a.1).w a.2 m = max 1 ((C.S a.1).w a.2 t) ∧ (C.S a.1).w a.2 (aux_sym_7938 ((C.S a.1).δ a.2) / m ^ k - ι c) < 1) →
        ((C.S b.1).w b.2 m = max 1 ((C.S b.1).w b.2 t) ∧ (C.S b.1).w b.2 (aux_sym_7938 ((C.S b.1).δ b.2) / m ^ k - ι c) < 1) :=
      fun a b h hh => ⟨aux_eq_lem_416 C hN aux_sym_9449 h_step_23329 hm' h hh.1, lt_of_norm_lem_5 hN hF hθ aux_sym_9449 aux_sym_8993 hm' h_step_17829 hb hlast hc1 h hh.1 hh.2⟩
    have s0 : (C.S x.1).w d (aux_sym_7938 ((C.S x.1).δ d) / m ^ k - ι c) < 1 := by
      rw [show aux_sym_7938 ((C.S x.1).δ d) / m ^ k - ι c = (aux_sym_7938 (C.S x.1).δ0 / m ^ k - ι c) +
        (aux_sym_7938 ((C.S x.1).δ d) - aux_sym_7938 (C.S x.1).δ0) / m ^ k by ring]
      exact lt_of_valuation_lem_93 h_step_8070 (aux_lt_lem_684 (S := C.S x.1) d (aux_lt_lem_770 hN hF hθ aux_sym_9449 hm' hI (Or.inr (aux_sym_7933 x)) d))
    obtain ⟨hI', hv'⟩ := aux_lem_7566 P he ⟨hI, s0⟩
    dsimp only at hI' hv'
    rw [show aux_sym_7938 (C.S x'.1).δ0 / m ^ k - ι c = (aux_sym_7938 ((C.S x'.1).δ d') / m ^ k - ι c) -
      (aux_sym_7938 ((C.S x'.1).δ d') - aux_sym_7938 (C.S x'.1).δ0) / m ^ k by ring]
    exact lt_of_valuation_lem_108 hv' (aux_lt_lem_684 (S := C.S x'.1) d' (aux_lt_lem_770 hN hF hθ aux_sym_9449 hm' hI' (Or.inr (aux_sym_7933 x')) d'))

end aux_sym_5167.AuxNs1900.AuxNs406
