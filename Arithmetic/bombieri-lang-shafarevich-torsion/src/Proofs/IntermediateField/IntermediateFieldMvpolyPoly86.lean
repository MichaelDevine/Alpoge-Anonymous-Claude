import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationMem
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583
open MvPolynomial IntermediateField Filter AuxNs ENNReal
noncomputable section

namespace AuxStruct286
variable (σ : AuxStruct286) {ι : Type} [Fintype ι]
def AuxNs2056 : Type := {q : σ.I → aux_sym_122 // ∀ N : ℕ, 0 < N → ∀ᶠ i in σ.U, (q i).v N = 1}
def aux_sym_8300 (q : σ.AuxNs2056) : ValuationSubring σ.Q := (σ.eventually_iff_lem_18 q.1).choose
theorem aux_lem_27858 (q : σ.AuxNs2056) : Over aux_sym_7787 (σ.aux_sym_8300 q) := (σ.eventually_iff_lem_18 q.1).choose_spec.1
theorem eventually_iff_lem_9 (q : σ.AuxNs2056) (x y : σ.Q) : (σ.aux_sym_8300 q).valuation x ≤ (σ.aux_sym_8300 q).valuation y ↔
    ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) ≤ (q.1 i).v (σ.rep y i) := ((σ.eventually_iff_lem_18 q.1).choose_spec.2 x y).trans ⟨fun ⟨N, hN, h⟩ =>
    (h.and (q.2 N hN)).mono fun i h => by simpa [h.2] using h.1, fun h => ⟨1, one_pos, by simpa using h⟩⟩
theorem eventually_iff_lem_5 (q : σ.AuxNs2056) (x : σ.Q) : ((σ.aux_sym_8300 q).valuation x = 1 ↔ ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) = 1) ∧
    ((σ.aux_sym_8300 q).valuation x < 1 ↔ ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) < 1) ∧
    (x ∈ σ.aux_sym_8300 q ↔ ∀ᶠ i in σ.U, σ.rep x i ∈ (q.1 i).1) := by
  have h1 : (σ.aux_sym_8300 q).valuation x ≤ 1 ↔ ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) ≤ 1 := by
    rw [← map_one (σ.aux_sym_8300 q).valuation, eventually_iff_lem_9]
    exact eventually_congr (σ.aux_lem_21447.mono fun i h => by rw [h, map_one])
  have h2 : 1 ≤ (σ.aux_sym_8300 q).valuation x ↔ ∀ᶠ i in σ.U, 1 ≤ (q.1 i).v (σ.rep x i) := by
    rw [← map_one (σ.aux_sym_8300 q).valuation, eventually_iff_lem_9]
    exact eventually_congr (σ.aux_lem_21447.mono fun i h => by rw [h, map_one])
  refine ⟨by simp only [le_antisymm_iff, eventually_and, h1, h2], by simp only [← not_le, h2, Ultrafilter.eventually_not], ?_⟩
  simpa only [ValuationSubring.valuation_le_one_iff] using h1
theorem eventually_eq_lem_39 (q : σ.AuxNs2056) (a : ι → σ.Q) : ∃ x, aux_sym_9734 (σ.aux_sym_8300 q) a = (σ.aux_sym_8300 q).valuation x ∧
    ∀ᶠ i in σ.U, aux_sym_9734 (q.1 i).1 (fun j => σ.rep (a j) i) = (q.1 i).v (σ.rep x i) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, by simp [aux_sym_9734]; rfl, σ.aux_lem_22072.mono fun i h => by simp [aux_sym_9734, h]; rfl⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => (σ.aux_sym_8300 q).valuation (a j)
  exact ⟨a j, le_antisymm (Finset.sup_le fun j _ => hj j)
    (Finset.le_sup (f := fun j => (σ.aux_sym_8300 q).valuation (a j)) (Finset.mem_univ j)),
    (eventually_all.2 fun j' => (σ.eventually_iff_lem_9 q _ _).1 (hj j')).mono fun i h => le_antisymm (Finset.sup_le fun j _ => h j)
      (Finset.le_sup (f := fun j => (q.1 i).v (σ.rep (a j) i)) (Finset.mem_univ j))⟩
theorem eventually_iff_lem_2 {ι' : Type} [Fintype ι'] (q : σ.AuxNs2056) (a : ι → σ.Q) (b : ι' → σ.Q) (x : σ.Q) :
    aux_sym_9734 (σ.aux_sym_8300 q) a ≤ (σ.aux_sym_8300 q).valuation x * aux_sym_9734 (σ.aux_sym_8300 q) b ↔ ∀ᶠ i in σ.U,
      aux_sym_9734 (q.1 i).1 (fun j => σ.rep (a j) i) ≤ (q.1 i).v (σ.rep x i) * aux_sym_9734 (q.1 i).1 fun j => σ.rep (b j) i := by
  obtain ⟨a', h1, h2⟩ := σ.eventually_eq_lem_39 q a
  obtain ⟨b', h3, h4⟩ := σ.eventually_eq_lem_39 q b
  rw [h1, h3, ← map_mul, eventually_iff_lem_9]
  exact eventually_congr ((h2.and (h4.and (σ.aux_lem_18978 x b'))).mono fun i h => by rw [h.1, h.2.1, h.2.2, map_mul])
def aux_sym_835 (q : σ.AuxNs2056) : σ.Q := ((fun i => ((q.1 i).aux_sym_78 : aux_sym_7787) : σ.I → aux_sym_7787) : σ.Q)
theorem intermediate_field_eventually_iff_lem (q : σ.AuxNs2056) : ∃ E : IntermediateField aux_sym_7787 σ.Q, ∀ a, a ∈ E ↔ ∀ᶠ i in σ.U, σ.rep a i ∈ (q.1 i).aux_sym_3254 := ⟨{
    carrier := {a | ∀ᶠ i in σ.U, σ.rep a i ∈ (q.1 i).aux_sym_3254}
    mul_mem' := fun {a b} ha hb => ((σ.aux_lem_18978 a b).and (Eventually.and ha hb)).mono fun i h => h.1 ▸ mul_mem h.2.1 h.2.2
    add_mem' := fun {a b} ha hb => ((σ.alg_hom_eventually_iff_lem a b 0 0).and (Eventually.and ha hb)).mono fun i h =>
      h.1.1 ▸ add_mem h.2.1 h.2.2
    algebraMap_mem' := fun c => (aux_lt_lem_724 c).elim fun N hN => ((σ.alg_hom_eventually_iff_lem 0 0 c 0).and (q.2 N hN.1)).mono fun i h =>
      h.1.2.2.2.2.1.symm ▸ hN.2 _ h.2
    inv_mem' := fun a ha => ((σ.alg_hom_eventually_iff_lem a a 0 0).and ha).mono fun i h => h.1.2.2.1 ▸ inv_mem h.2 }, fun _ => Iff.rfl⟩
def intermediateFieldDef_50 (q : σ.AuxNs2056) : IntermediateField aux_sym_7787 σ.Q := (σ.intermediate_field_eventually_iff_lem q).choose
theorem eventually_iff_lem_12 (q : σ.AuxNs2056) (a) : a ∈ σ.intermediateFieldDef_50 q ↔ ∀ᶠ i in σ.U, σ.rep a i ∈ (q.1 i).aux_sym_3254 := (σ.intermediate_field_eventually_iff_lem q).choose_spec a
def aux_sym_3999 (s : Set σ.AuxNs2056) : ℝ≥0∞ :=
  ⨅ (T : σ.I → Set aux_sym_122) (_ : ∀ q ∈ s, ∀ᶠ i in σ.U, q.1 i ∈ T i), σ.aux_sym_6583 fun i => aux_decl_22 (T i)
theorem le_of_eventually_lem_7 {s : Set σ.AuxNs2056} (T : σ.I → Set aux_sym_122) (h : ∀ q ∈ s, ∀ᶠ i in σ.U, q.1 i ∈ T i) :
    σ.aux_sym_3999 s ≤ σ.aux_sym_6583 fun i => aux_decl_22 (T i) := iInf₂_le T h
theorem le_of_eventually_lem_8 {s : Set σ.AuxNs2056} (T : σ.I → Set aux_sym_122) (h : ∀ q : σ.AuxNs2056, (∀ᶠ i in σ.U, q.1 i ∈ T i) → q ∈ s) :
    (σ.aux_sym_6583 fun i => aux_decl_22 (T i)) ≤ σ.aux_sym_3999 s := by
  refine le_iInf₂ fun T' hT' => ?_
  by_cases e : ∀ n : ℕ, ∀ᶠ i in σ.U, ∃ O : aux_sym_122, O ∈ T i ∧ O ∉ T' i ∧ ∀ N : ℕ, 0 < N → N ≤ n → O.v N = 1
  · obtain ⟨q, hq⟩ := σ.aux_decl_431 _ (fun n n' i O l h => ⟨h.1, h.2.1, fun N h0 hN => h.2.2 N h0 (hN.trans l)⟩) e
    obtain ⟨i, h1, h2⟩ := ((hq 0).and (hT' _ (h ⟨q, fun N hN => (hq N).mono fun i h => h.2.2 N hN le_rfl⟩
      ((hq 0).mono fun i h => h.1)))).exists
    exact (h1.2.1 h2).elim
  obtain ⟨n, hn⟩ := not_forall.1 e
  refine (σ.le_of_eventually_ennreal_lem (g := fun i => aux_decl_22 (T' i) + aux_decl_22 {O | O.v (n.factorial : aux_sym_7787) ≠ 1})
    ((Ultrafilter.eventually_not.2 hn).mono fun i h => (aux_le_lem_6711 fun O hO => ?_).trans (aux_le_lem_1034 _ _))).trans_eq ?_
  · refine or_iff_not_imp_left.2 fun h' e => h ⟨O, hO, h', fun N h0 hN => ?_⟩
    exact ((O.1.valuation_le_one_iff _).2 (natCast_mem _ N)).eq_or_lt.resolve_right fun l =>
      ((O.aux_lem_29943.2 _).2 (((O.aux_lem_29943.2 N).1 l).trans (Nat.dvd_factorial h0 hN))).ne e
  · rw [eq_of_ennreal_nnreal_lem_8, σ.eq_zero_of_ennreal_nnreal_lem (aux_ne_lem_77 n.factorial_pos), add_zero]
theorem aux_eq_zero_lem_1242 : σ.aux_sym_3999 ∅ = 0 := le_zero_iff.1 ((σ.le_of_eventually_lem_7 (fun _ => ∅) fun _ h => h.elim).trans_eq
  (by rw [aux_eq_zero_lem_805]; exact σ.eq_zero_of_ennreal_nnreal_lem ENNReal.zero_ne_top))
theorem aux_le_lem_4911 (s s' : Set σ.AuxNs2056) (h : s ⊆ s') : σ.aux_sym_3999 s ≤ σ.aux_sym_3999 s' := le_iInf₂ fun T hT => σ.le_of_eventually_lem_7 T fun q hq => hT q (h hq)
theorem aux_le_lem_4672 (s s' : Set σ.AuxNs2056) : σ.aux_sym_3999 (s ∪ s') ≤ σ.aux_sym_3999 s + σ.aux_sym_3999 s' := by
  conv_rhs => simp only [aux_sym_3999, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun T' h' => le_iInf₂ fun T h => (σ.le_of_eventually_lem_7 (fun i => T i ∪ T' i) fun q hq => hq.elim
    (fun e => (h q e).mono fun _ => .inl) fun e => (h' q e).mono fun _ => .inr).trans ?_
  rw [← eq_of_ennreal_nnreal_lem_8]
  exact σ.le_of_eventually_ennreal_lem (.of_forall fun i => aux_le_lem_1034 _ _)
theorem aux_eq_lem_8986 (a : σ.Q) : σ.aux_sym_3999 {q | a ∉ σ.intermediateFieldDef_50 q} = σ.aux_sym_5212 a := by
  have e : ∀ q : σ.AuxNs2056, a ∉ σ.intermediateFieldDef_50 q ↔ ∀ᶠ i in σ.U, q.1 i ∈ {O : aux_sym_122 | σ.rep a i ∉ O.aux_sym_3254} := fun q =>
    (not_congr (σ.eventually_iff_lem_12 q a)).trans Ultrafilter.eventually_not.symm
  rw [aux_sym_5212, aux_eq_lem_283]
  simp only [ennreal_eq_lem_2]
  exact le_antisymm (σ.le_of_eventually_lem_7 _ fun q => (e q).1) (σ.le_of_eventually_lem_8 _ fun q => (e q).2)
theorem eventually_eq_lem_36 (q : σ.AuxNs2056) : ∀ᶠ i in σ.U, σ.rep (σ.aux_sym_835 q) i = (q.1 i).aux_sym_78 := σ.aux_eq_lem_16547 _
theorem aux_ne_zero_lem_992 (q : σ.AuxNs2056) : σ.aux_sym_835 q ≠ 0 ∧ (σ.aux_sym_8300 q).valuation (σ.aux_sym_835 q) < 1 ∧
    ∀ a ∈ σ.intermediateFieldDef_50 q, (σ.aux_sym_8300 q).valuation a < 1 → (σ.aux_sym_8300 q).valuation a ≤ (σ.aux_sym_8300 q).valuation (σ.aux_sym_835 q) := by
  refine ⟨fun e => ?_, (σ.eventually_iff_lem_5 q _).2.1.2 ((σ.eventually_eq_lem_36 q).mono fun i h => h ▸ ((q.1 i).aux_lem_29943.2 _).2 dvd_rfl),
    fun a ha h => (σ.eventually_iff_lem_9 q _ _).2 (((σ.eventually_eq_lem_36 q).and (((σ.eventually_iff_lem_12 q a).1 ha).and ((σ.eventually_iff_lem_5 q _).2.1.1 h))).mono
      fun i h => h.1 ▸ (q.1 i).aux_lem_15232.1 _ h.2.1 h.2.2)⟩
  obtain ⟨i, h1, h2⟩ := ((σ.eventually_eq_lem_36 q).and σ.aux_lem_22072).exists
  exact Nat.cast_ne_zero.2 (q.1 i).aux_lem_29943.1.ne_zero (by rw [← h1, e, h2])
theorem mem_of_poly_coeff_lem_9 (q : σ.AuxNs2056) (χ : Polynomial σ.Q) (a) (hm : χ.Monic) (hc : ∀ i, χ.coeff i ∈ σ.intermediateFieldDef_50 q ∧ χ.coeff i ∈ σ.aux_sym_8300 q)
    (h0 : χ.eval a = 0) (h1 : (σ.aux_sym_8300 q).valuation (χ.derivative.eval a) = 1) : a ∈ σ.intermediateFieldDef_50 q := by
  obtain ⟨p, h2, h3⟩ := σ.poly_eventually_eq_zero_lem χ
  have h4 := (eventually_all_finset χ.support).2 fun n _ =>
    ((σ.eventually_iff_lem_12 q _).1 (hc n).1).and ((σ.eventually_iff_lem_5 q _).2.2.1 (hc n).2)
  refine (σ.eventually_iff_lem_12 q a).2 ?_
  filter_upwards [h2, h3 a, h4, (σ.eventually_iff_lem_5 q _).1.1 h1, σ.aux_lem_21447, σ.aux_lem_22072] with i h2 h3 h4 h5 e1 e0
  refine (q.1 i).aux_lem_15232.2 (p i) _ ?_ (fun n => ?_) (by rw [← h3.1, h0, e0]) (h3.2 ▸ h5)
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, h2.1]
    rcases h2.2 χ.natDegree with h | h <;> rw [hm.coeff_natDegree] at h
    exacts [(one_ne_zero h.2).elim, h.2.trans e1]
  · rcases h2.2 n with h | h
    exacts [h.1 ▸ ⟨zero_mem _, zero_mem _⟩, h.2 ▸ h4 n h.1]
theorem AuxNs823.aux_sym_233 {σ : AuxStruct286} {a : σ.Q} {D : ℕ} (h : σ.AuxNs823 a D) : 1 ≤ D := h.exists.elim fun _ h =>
  (minpoly.natDegree_pos (Algebra.IsAlgebraic.isAlgebraic _).isIntegral).trans_le h
theorem eventually_lem_26 (Φ : σ.I → ℕ → Prop) (h0 : ∀ᶠ i in σ.U, Φ i 0)
    (h : ∀ m : σ.I → ℕ, (∀ᶠ i in σ.U, Φ i (m i)) → ∀ᶠ i in σ.U, Φ i (m i + 1)) (n : σ.I → ℕ) :
    ∀ᶠ i in σ.U, Φ i (n i) := by
  by_contra e
  have : ∀ᶠ i in σ.U, ∃ m, Φ i m ∧ ¬ Φ i (m + 1) := (h0.and (Ultrafilter.eventually_not.2 e)).mono fun i h =>
    by_contra fun e => h.2 (Nat.rec h.1 (fun m hm => by_contra fun e' => e ⟨m, hm, e'⟩) (n i))
  obtain ⟨m, hm⟩ := this.choice
  exact ((h m (hm.mono fun _ h => h.1)).and hm).exists.elim fun _ h => h.2.2 h.1
theorem _root_.aux_sym_10583.Over.alg_hom_eq_lem_216 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {O : ValuationSubring Ω} (h : Over k O)
    {c : k} (hc : c ≠ 0) : O.valuation (algebraMap k Ω c) = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff _).2 (h c)) ?_
  have := (O.valuation_le_one_iff _).2 (h c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 hc)))] at this
theorem _root_.aux_sym_10583.Over.mvpoly_ideal_iff_lem {k Ω τ : Type} [Field k] [Field Ω] [Algebra k Ω] {O : ValuationSubring Ω} (h : Over k O)
    {y : τ → Ω} (hy : ∀ i, y i ∈ O) : ∃ p : Ideal (MvPolynomial τ k), p.IsPrime ∧ ∀ P, O.valuation (aeval y P) ≤ 1 ∧
      (P ∈ p ↔ O.valuation (aeval y P) < 1) ∧ (P ∉ p ↔ O.valuation (aeval y P) = 1) := by
  have m : ∀ P : MvPolynomial τ k, aeval y P ∈ O := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => rw [aeval_C]; exact h c
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy i)
  refine ⟨(IsLocalRing.maximalIdeal O).comap ((aeval y : _ →ₐ[k] Ω).toRingHom.codRestrict O m), inferInstance, fun P => ?_⟩
  have l := (O.valuation_le_one_iff _).2 (m P)
  have e := O.valuation_lt_one_iff ⟨_, m P⟩
  exact ⟨l, e, (not_congr e).trans (not_lt.trans ⟨l.antisymm, fun e => e.ge⟩)⟩
theorem eventually_eq_lem_25 (S : aux_sym_10109 aux_sym_7787) (x) (n : σ.I → ℕ) : ∀ᶠ i in σ.U, (fun j => σ.rep (σ.aux_sym_1032 S x n j) i) = S.aux_sym_387^[n i] x :=
  (eventually_all.2 fun j => σ.aux_eq_lem_16547 fun i => S.aux_sym_387^[n i] x j).mono fun _ h => funext h
theorem aux_eq_lem_13216 (S : aux_sym_10109 aux_sym_7787) (x) (n : σ.I → ℕ) (q : σ.AuxNs2056) (hx : S.AuxNs235 x) : aux_sym_9734 (σ.aux_sym_8300 q) (σ.aux_sym_1032 S x n) = 1 := by
  have e : ∀ m, aux_sym_9734 (σ.aux_sym_8300 q) (σ.aux_sym_1032 S x m) = 1 ↔ ∀ᶠ i in σ.U, aux_sym_9734 (q.1 i).1 (S.aux_sym_387^[m i] x) = 1 := fun m => by
    obtain ⟨a, h1, h2⟩ := σ.eventually_eq_lem_39 q (σ.aux_sym_1032 S x m)
    rw [h1, (σ.eventually_iff_lem_5 q a).1]
    exact eventually_congr ((h2.and (σ.eventually_eq_lem_25 S x m)).mono fun i h => by rw [← h.1, h.2])
  refine (e n).2 (σ.eventually_lem_26 (fun i m => aux_sym_9734 (q.1 i).1 (S.aux_sym_387^[m] x) = 1) ((e fun _ => 0).1 ?_) (fun m h =>
    (e fun i => m i + 1).1 ?_) n)
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 (S.aux_ne_zero_lem_375 hx 0)
    exact le_antisymm (Finset.sup_le fun j _ => ((σ.aux_sym_8300 q).valuation_le_one_iff _).2 (σ.aux_lem_27858 q (x j)))
      (((σ.aux_lem_27858 q).alg_hom_eq_lem_216 hj).ge.trans (Finset.le_sup (f := fun j => (σ.aux_sym_8300 q).valuation (σ.aux_sym_1032 S x (fun _ => 0) j))
        (Finset.mem_univ j)))
  · rw [← aux_eq_lem_967, (S.aux_eq_lem_6177 (σ.aux_lem_14622 S hx.1 m) _ (σ.aux_lem_27858 q)).1, (e m).2 h, one_pow]
theorem aeval_eq_lem_105 (S : aux_sym_10109 aux_sym_7787) (x) (n : σ.I → ℕ) (D) (q : σ.AuxNs2056) (hx : S.AuxNs235 x) (hD : S.AuxNs190 D) (h : S.AuxNs5436 D) :
    ∃ P ∈ D, (σ.aux_sym_8300 q).valuation (aeval (σ.aux_sym_1032 S x n) P) = 1 := by
  have hS : S.AuxNs5212 := fun p hp h => (Nat.cast_ne_zero.2 hp.ne_zero h).elim
  choose G hG using fun D : Ideal S.R => (IsNoetherian.noetherian D : D.FG)
  choose p hp hp' using fun m => (σ.aux_lem_27858 q).mvpoly_ideal_iff_lem (y := σ.aux_sym_1032 S x m) fun j => ((σ.aux_sym_8300 q).valuation_le_one_iff _).1
    ((Finset.le_sup (f := fun j => (σ.aux_sym_8300 q).valuation (σ.aux_sym_1032 S x m j)) (Finset.mem_univ j)).trans_eq (σ.aux_eq_lem_13216 S x m q hx))
  have e : ∀ m, (∀ D ∈ {D | S.AuxNs190 D ∧ S.AuxNs5436 D}, ¬ D ≤ p m) ↔ ∀ᶠ i in σ.U, ∀ D ∈ {D | S.AuxNs190 D ∧ S.AuxNs5436 D},
      ∃ P ∈ (G D : Set S.R), (q.1 i).v (aeval (S.aux_sym_387^[m i] x) P) = 1 := fun m => by
    rw [eventually_all_finite (S.aux_lem_4158 hS)]
    refine forall₂_congr fun D _ => ?_
    rw [Ultrafilter.eventually_exists_mem_iff (G D).finite_toSet]
    conv_lhs => rw [← hG D, Submodule.span_le, Set.not_subset]
    refine exists_congr fun P => and_congr_right' (((hp' m P).2.2.trans (σ.eventually_iff_lem_5 q _).1).trans (eventually_congr ?_))
    exact ((σ.aeval_lem_41 _ P).and (σ.eventually_eq_lem_25 S x m)).mono fun i h => by rw [h.1, h.2]
  have := (e n).2 (σ.eventually_lem_26 (fun i m => ∀ D ∈ {D | S.AuxNs190 D ∧ S.AuxNs5436 D}, ∃ P ∈ (G D : Set S.R),
    (q.1 i).v (aeval (S.aux_sym_387^[m] x) P) = 1) ((e fun _ => 0).1 fun D hD l => ?_) (fun m h =>
      (e fun i => m i + 1).1 fun D hD l => ?_) n) D ⟨hD, h⟩
  · obtain ⟨P, h1, h2⟩ := Set.not_subset.1 this
    exact ⟨P, h1, (hp' n P).2.2.1 h2⟩
  · obtain ⟨P, h1, h2⟩ := S.eval_ne_zero_lem_26 hx hD.1 hD.2
    refine (hp' _ P).2.2.2 ?_ (l h1)
    rw [← (σ.aux_lem_27858 q).alg_hom_eq_lem_216 h2]
    exact congrArg _ (comp_aeval_apply x (Algebra.ofId aux_sym_7787 σ.Q) P).symm
  · obtain ⟨D', h1, h2, h3⟩ := S.le_of_ideal_lem_94 hS (hp m) (fun P hP => (hp' m P).2.1.2 (by
      rw [RingHom.mem_ker.1 (σ.aux_lem_14622 S hx.1 m hP), map_zero]; exact zero_lt_one)) hD.1 hD.2 fun P hP =>
        Ideal.mem_comap.2 ((hp' m _).2.1.2 (by
          rw [aeval_bind₁]; exact (congrArg (fun y => (σ.aux_sym_8300 q).valuation (aeval y P)) (σ.aux_eq_lem_967 S x m)).trans_lt
            ((hp' _ P).2.1.1 (l hP))))
    exact (e m).2 h D' ⟨h1, h2⟩ h3

section
variable {ι' B κ : Type} [Fintype ι'] [Fintype B] [Fintype κ]
def eventuallyEnnrealNnrealDef (j : B → σ.Q) (u : B → κ → σ.Q) (c : ℝ≥0∞) : Prop := ∃ f : σ.I → ℝ,
  (∀ᶠ i in σ.U, AuxNs4479 (fun β => σ.rep (j β) i) (fun β k => σ.rep (u β k) i) (f i)) ∧ σ.aux_decl_25 f ≤ c
theorem aux_lem_22219 : σ.eventuallyEnnrealNnrealDef (fun _ : Unit => 1) (fun _ (_ : Unit) => 1) 0 := ⟨fun _ => 0, σ.aux_lem_21447.mono fun i h => by simpa only [h] using aux_lem_6877,
  by simp [aux_decl_25]⟩
theorem of_ennreal_nnreal_lem_2 {j : B → σ.Q} {u : B → κ → σ.Q} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ ε : ℝ, 0 < ε → σ.eventuallyEnnrealNnrealDef j u (ENNReal.ofReal ε * c)) : σ.eventuallyEnnrealNnrealDef j u 0 := by
  obtain ⟨f, hf⟩ := σ.aux_decl_431 (fun n i (x : ℝ) => AuxNs4479 (fun β => σ.rep (j β) i) (fun β k => σ.rep (u β k) i) x ∧
    ∀ m ≤ n, (m + 1 : ℝ) * x ≤ 1 * σ.J i + 0) (fun n n' i x l h => ⟨h.1, fun m hm => h.2 m (hm.trans l)⟩) fun n => by
      have c0 := c.toReal_nonneg
      obtain ⟨f, h1, h2⟩ := h (1 / ((n + 1) * (c.toReal + 1))) (by positivity)
      have h3 : σ.aux_decl_25 f < ENNReal.ofReal (1 / (n + 1)) := h2.trans_lt (by
        conv_lhs => rw [← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal c0]
        rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [n.cast_nonneg (α := ℝ)])
      filter_upwards [h1, σ.eventually_le_of_ennreal_lem h3, σ.aux_sym_6638.eventually_ge_atTop 0] with i h1 h3 h4
      refine ⟨f i, h1, fun m hm => ?_⟩
      have : (m + 1 : ℝ) * (1 / (n + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_succ hm
      nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ m + 1)]
  refine ⟨f, (hf 0).mono fun _ h => h.1, not_lt.1 fun l => ?_⟩
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt l.ne' ENNReal.one_ne_top
  have := σ.le_of_eventually_lem (by positivity) zero_le_one ((hf n).mono fun _ h => h.2 n le_rfl)
  rw [aux_eq_lem_10624, ENNReal.ofReal_one, one_mul] at this
  refine hn.not_ge (le_trans (mul_le_mul_left ?_ _) this)
  rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (by linarith)
theorem le_of_ennreal_nnreal_lem_11 {a : ι → σ.Q} (b : ι' → σ.Q) (ha : a ≠ 0) {j : B → σ.Q} {u : B → κ → σ.Q} {c : ℝ≥0∞}
    (hc : σ.eventuallyEnnrealNnrealDef j u c) (r M n : ℕ) {g : σ.Q} (hg : g ≠ 0) (s s' : Set σ.AuxNs2056)
    (h0 : ∀ O : ValuationSubring σ.Q, Over aux_sym_7787 O → ∃ β, O.valuation g * aux_sym_9734 O a ≤ O.valuation (j β) ^ r * aux_sym_9734 O b ^ n)
    (h1 : ∀ q ∉ s', ∃ β, (∀ k, (σ.aux_sym_8300 q).valuation (u β k) = 1) ∧
      (σ.aux_sym_8300 q).valuation g * aux_sym_9734 (σ.aux_sym_8300 q) a ≤ (σ.aux_sym_8300 q).valuation (j β) ^ r * aux_sym_9734 (σ.aux_sym_8300 q) b ^ n)
    (h2 : ∀ q ∈ s, ∃ β, (σ.aux_sym_8300 q).valuation g * aux_sym_9734 (σ.aux_sym_8300 q) a ≤
      (σ.aux_sym_8300 q).valuation (j β) ^ r * (σ.aux_sym_8300 q).valuation (σ.aux_sym_835 q) ^ (r + M) * aux_sym_9734 (σ.aux_sym_8300 q) b ^ n) :
    σ.aux_sym_9676 a + M * σ.aux_sym_3999 s ≤ n * σ.aux_sym_9676 b + r * c + r * σ.aux_sym_3999 s' := by
  obtain ⟨τ, _, b', e1, -, e2⟩ := σ.eventually_ne_zero_lem_4 b n
  simp only [← e1, ← aux_eq_lem_11823 _ g, ← map_pow, ← map_mul] at h0 h1 h2
  rw [← σ.aux_eq_lem_1261 a hg]
  replace ha := smul_ne_zero hg ha
  generalize g • a = a at h0 h1 h2 ha
  obtain ⟨N, hN, ht⟩ := σ.transfer a b' _ h0
  obtain ⟨f, hf, hc⟩ := hc
  have rj := eventually_all.2 fun β => σ.aux_lem_8620 (j β) r
  have m := σ.le_of_eventually_ennreal_lem ((ht.and (hf.and (rj.and ((σ.aux_ne_zero_lem_1111 ha).and e2)))).mono fun i ⟨ht, hf, rj, ha, e2⟩ =>
    (log_ennreal_le_of_place_lem (b := fun j => σ.rep (b' j) i) ha hf r M N hN (by simpa only [rj] using ht.1)
      (by simpa only [rj] using ht.2)).trans (add_le_add_left (ENNReal.ofReal_add_le.trans (add_le_add_left
        (ENNReal.ofReal_add_le.trans_eq (congrArg₂ (· + ·) ((congrArg _ e2).trans (ENNReal.ofReal_mul n.cast_nonneg))
          (ENNReal.ofReal_mul r.cast_nonneg))) _)) _))
  rw [eq_of_ennreal_nnreal_lem_8, eq_of_ennreal_nnreal_lem_8, eq_of_ennreal_nnreal_lem_8, eq_of_ennreal_nnreal_lem_8, σ.eq_of_ennreal_nnreal_lem_6 (natCast_ne_top _), σ.eq_of_ennreal_nnreal_lem_6 (natCast_ne_top _),
    σ.eq_of_ennreal_nnreal_lem_6 ofReal_ne_top, σ.eq_of_ennreal_nnreal_lem_6 ofReal_ne_top, σ.eq_zero_of_ennreal_nnreal_lem ofReal_ne_top, add_zero, ← aux_eq_lem_283, ← aux_eq_lem_283, ← aux_eq_lem_283,
    ofReal_natCast, ofReal_natCast] at m
  refine (add_le_add_right (mul_le_mul_right (σ.le_of_eventually_lem_7 _ fun q hq => ?_) _) _).trans (m.trans (add_le_add
    (add_le_add_right (mul_le_mul_right hc _) _) (mul_le_mul_right (σ.le_of_eventually_lem_8 _ fun q hq => by_contra fun e => ?_) _)))
  · obtain ⟨β, h⟩ := h2 q hq
    filter_upwards [(σ.eventually_iff_lem_2 q _ _ _).1 h, σ.aux_lem_18978 (j β ^ r) (σ.aux_sym_835 q ^ (r + M)), rj, σ.aux_lem_8620 (σ.aux_sym_835 q) (r + M),
      σ.eventually_eq_lem_36 q] with i h e1 e2 aux_sym_7858 aux_sym_755
    exact ⟨β, by rwa [e1, e2, aux_sym_7858, aux_sym_755] at h⟩
  · obtain ⟨β, hu, h⟩ := h1 q e
    obtain ⟨i, h, hq, e2, hu⟩ := (((σ.eventually_iff_lem_2 q _ _ _).1 h).and (hq.and (rj.and
      (eventually_all.2 fun k => (σ.eventually_iff_lem_5 q _).1.1 (hu k))))).exists
    exact hq ⟨β, hu, by rwa [e2] at h⟩
end
theorem aux_lem_29722 (a : ι → σ.Q) (i : ι) (M : ℕ) (h : a i ≠ 0) : M * σ.aux_sym_3999 {q | (σ.aux_sym_8300 q).valuation (a i) ≤
    (σ.aux_sym_8300 q).valuation (σ.aux_sym_835 q) ^ M * aux_sym_9734 (σ.aux_sym_8300 q) a} ≤ σ.aux_sym_9676 a := by
  have l : ∀ O : ValuationSubring σ.Q, O.valuation (a i) ≤ aux_sym_9734 O a := fun O =>
    Finset.le_sup (f := fun i => O.valuation (a i)) (Finset.mem_univ i)
  have v : ∀ O : ValuationSubring σ.Q, aux_sym_9734 O (fun _ : Unit => (1 : σ.Q)) = 1 := fun O => by simp [aux_sym_9734]
  simpa [aux_eq_zero_lem_306] using σ.le_of_ennreal_nnreal_lem_11 (a := fun _ : Unit => 1) a (fun e => one_ne_zero (congrFun e ())) σ.aux_lem_22219 0 M 1 h
    _ ∅ (fun O _ => ⟨(), by simpa [v] using l O⟩) (fun q _ => ⟨(), by simpa [v] using l _⟩)
    fun q (hq : q ∈ {q | (σ.aux_sym_8300 q).valuation (a i) ≤ (σ.aux_sym_8300 q).valuation (σ.aux_sym_835 q) ^ M * aux_sym_9734 (σ.aux_sym_8300 q) a}) =>
      ⟨(), by simpa [v] using hq⟩

structure aux_sym_6599 : Type 1 where
  P : Type
  O : P → ValuationSubring σ.Q
  ϖ : P → σ.Q
  aux_sym_3254 : P → IntermediateField aux_sym_7787 σ.Q
  mass : Set P → ℝ≥0∞
  aux_sym_7916 : ∀ q, Over aux_sym_7787 (O q)
  fld_1558 : ∀ q, ϖ q ≠ 0
  fld_2930 : ∀ q, (O q).valuation (ϖ q) < 1
  discrete : ∀ q, ∀ a ∈ aux_sym_3254 q, (O q).valuation a < 1 → (O q).valuation a ≤ (O q).valuation (ϖ q)
  aux_sym_8473 : ∀ q (χ : Polynomial σ.Q) (a), χ.Monic → (∀ i, χ.coeff i ∈ aux_sym_3254 q ∧ χ.coeff i ∈ O q) → χ.eval a = 0 →
    (O q).valuation (χ.derivative.eval a) = 1 → a ∈ aux_sym_3254 q
  empty : mass ∅ = 0
  mono : ∀ s s', s ⊆ s' → mass s ≤ mass s'
  union : ∀ s s', mass (s ∪ s') ≤ mass s + mass s'
  fld_2475 : ∀ a, mass {q | a ∉ aux_sym_3254 q} ≤ σ.aux_sym_5212 a
  aux_sym_10890 : ∀ a D, σ.AuxNs823 a D → σ.aux_sym_5212 a ≤ D * mass {q | a ∉ aux_sym_3254 q}
  zero : ∀ (ι : Type) [Fintype ι] (a : ι → σ.Q) (i : ι) (M : ℕ), a i ≠ 0 →
    M * mass {q | (O q).valuation (a i) ≤ (O q).valuation (ϖ q) ^ M * aux_sym_9734 (O q) a} ≤ σ.aux_sym_9676 a
  aux_sym_3986 : ∀ (S : aux_sym_10109 aux_sym_7787) (x) (n : σ.I → ℕ) (D) (q), S.AuxNs235 x → S.AuxNs190 D → S.AuxNs5436 D →
    ∃ P ∈ D, (O q).valuation (aeval (σ.aux_sym_1032 S x n) P) = 1
  prim : ∀ (S : aux_sym_10109 aux_sym_7787) (x) (n : σ.I → ℕ) (q), S.AuxNs235 x → aux_sym_9734 (O q) (σ.aux_sym_1032 S x n) = 1

def aux_decl_340 : σ.aux_sym_6599 where
  P := σ.AuxNs2056
  O := σ.aux_sym_8300
  ϖ := σ.aux_sym_835
  aux_sym_3254 := σ.intermediateFieldDef_50
  mass := σ.aux_sym_3999
  aux_sym_7916 := σ.aux_lem_27858
  fld_1558 q := (σ.aux_ne_zero_lem_992 q).1
  fld_2930 q := (σ.aux_ne_zero_lem_992 q).2.1
  discrete q := (σ.aux_ne_zero_lem_992 q).2.2
  aux_sym_8473 := σ.mem_of_poly_coeff_lem_9
  empty := σ.aux_eq_zero_lem_1242
  mono := σ.aux_le_lem_4911
  union := σ.aux_le_lem_4672
  fld_2475 a := (σ.aux_eq_lem_8986 a).le
  aux_sym_10890 a D h := by rw [σ.aux_eq_lem_8986 a]; exact le_mul_of_one_le_left' (by exact_mod_cast h.aux_sym_233)
  zero _ _ a i M h := σ.aux_lem_29722 a i M h
  aux_sym_3986 := σ.aeval_eq_lem_105
  prim := σ.aux_eq_lem_13216

theorem card_i_union_le_of_ennreal_lem (s : ι → Set σ.AuxNs2056) (c : ℝ≥0∞) (h : ∀ i, σ.aux_sym_3999 (s i) ≤ c) : σ.aux_sym_3999 (⋃ i, s i) ≤ Fintype.card ι * c := by
  classical
  have : ∀ t : Finset ι, σ.aux_sym_3999 (⋃ i ∈ t, s i) ≤ t.card * c := fun t => by
    induction t using Finset.induction_on with
    | empty => simp [aux_eq_zero_lem_1242]
    | insert i t hi ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hi, Nat.cast_succ, add_mul, one_mul, add_comm]
      exact (σ.aux_le_lem_4672 _ _).trans (add_le_add (h i) ih)
  simpa using this Finset.univ
theorem aux_eq_zero_lem_120 (s : ι → σ.Q) (h : ∀ i, σ.aux_sym_270 (s i)) : σ.aux_sym_3999 {q | ∃ i, s i ∉ σ.intermediateFieldDef_50 q} = 0 := by
  rw [Set.setOf_exists]
  simpa using σ.card_i_union_le_of_ennreal_lem _ 0 fun i => ((σ.aux_eq_lem_8986 (s i)).trans (h i).2.1).le
theorem card_le_lem_102 (s : ι → σ.Q) (h : ∀ a ∈ aux_sym_138 s, σ.aux_sym_270 a) (h0 : ∀ i, s i ≠ 0) :
    σ.aux_sym_3999 {q | ∃ i, (σ.aux_sym_8300 q).valuation (s i) ≠ aux_sym_9734 (σ.aux_sym_8300 q) s} ≤ Fintype.card ι * σ.aux_sym_9676 s := by
  rw [Set.setOf_exists]
  refine σ.card_i_union_le_of_ennreal_lem _ _ fun i => ?_
  have h1 := σ.aux_lem_29722 s i 1 (h0 i)
  rw [Nat.cast_one, one_mul, ← add_zero (σ.aux_sym_3999 _), ← σ.aux_eq_zero_lem_120 (fun j => s i / s j) fun j => h _ ⟨i, j, rfl⟩] at h1
  refine (σ.aux_le_lem_4911 _ _ fun q hq => or_iff_not_imp_right.2 fun e => ?_).trans ((σ.aux_le_lem_4672 _ _).trans h1)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun i => (σ.aux_sym_8300 q).valuation (s i)
  have p := zero_lt_iff.2 ((map_ne_zero (σ.aux_sym_8300 q).valuation).2 (h0 j))
  have := (σ.aux_ne_zero_lem_992 q).2.2 (s i / s j) (not_not.1 fun e' => e ⟨j, e'⟩) (by
    rw [map_div₀, div_lt_one₀ p, ← hj]
    exact lt_of_le_of_ne (Finset.le_sup (f := fun i => (σ.aux_sym_8300 q).valuation (s i)) (Finset.mem_univ i)) hq)
  rwa [map_div₀, div_le_iff₀ p, ← hj, ← pow_one ((σ.aux_sym_8300 q).valuation (σ.aux_sym_835 q))] at this
theorem aux_eq_zero_lem_1571 (s : ι → σ.Q) (h : ∀ i, σ.aux_sym_270 (s i)) : σ.aux_sym_3999 {q | ∃ i, s i ∉ σ.intermediateFieldDef_50 q} = 0 := σ.aux_eq_zero_lem_120 s h
end AuxStruct286

end
end aux_sym_10583
