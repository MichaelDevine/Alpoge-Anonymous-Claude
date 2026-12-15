import Proofs.ArtinGalois.ArtinGaloisNs3042ArtinGaloisMem
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open MvPolynomial IntermediateField Filter PolynomialRingsNs ENNReal
noncomputable section

namespace CoreArithmeticNs3364
variable (σ : CoreArithmeticNs3364) {ι : Type} [Fintype ι]
def MatrixLinearNs812 : Type := {q : σ.I → WittSubspaceNs26 // ∀ N : ℕ, 0 < N → ∀ᶠ i in σ.U, (q i).v N = 1}
def artinGaloisDef_1218 (q : σ.MatrixLinearNs812) : ValuationSubring σ.Q := (σ.artin_galois_eventually_of_val_lem q.1).choose
theorem val_iff_lem_408 (q : σ.MatrixLinearNs812) : Over ArtinGaloisStruct462 (σ.artinGaloisDef_1218 q) := (σ.artin_galois_eventually_of_val_lem q.1).choose_spec.1
theorem val_iff_lem_144 (q : σ.MatrixLinearNs812) (x y : σ.Q) : (σ.artinGaloisDef_1218 q).valuation x ≤ (σ.artinGaloisDef_1218 q).valuation y ↔
    ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) ≤ (q.1 i).v (σ.rep y i) := ((σ.artin_galois_eventually_of_val_lem q.1).choose_spec.2 x y).trans ⟨fun ⟨N, hN, h⟩ =>
    (h.and (q.2 N hN)).mono fun i h => by simpa [h.2] using h.1, fun h => ⟨1, one_pos, by simpa using h⟩⟩
theorem val_iff_lem_94 (q : σ.MatrixLinearNs812) (x : σ.Q) : ((σ.artinGaloisDef_1218 q).valuation x = 1 ↔ ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) = 1) ∧
    ((σ.artinGaloisDef_1218 q).valuation x < 1 ↔ ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) < 1) ∧
    (x ∈ σ.artinGaloisDef_1218 q ↔ ∀ᶠ i in σ.U, σ.rep x i ∈ (q.1 i).1) := by
  have h1 : (σ.artinGaloisDef_1218 q).valuation x ≤ 1 ↔ ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) ≤ 1 := by
    rw [← map_one (σ.artinGaloisDef_1218 q).valuation, val_iff_lem_144]
    exact eventually_congr (σ.artin_galois_eventually_lem_120.mono fun i h => by rw [h, map_one])
  have h2 : 1 ≤ (σ.artinGaloisDef_1218 q).valuation x ↔ ∀ᶠ i in σ.U, 1 ≤ (q.1 i).v (σ.rep x i) := by
    rw [← map_one (σ.artinGaloisDef_1218 q).valuation, val_iff_lem_144]
    exact eventually_congr (σ.artin_galois_eventually_lem_120.mono fun i h => by rw [h, map_one])
  refine ⟨by simp only [le_antisymm_iff, eventually_and, h1, h2], by simp only [← not_le, h2, Ultrafilter.eventually_not], ?_⟩
  simpa only [ValuationSubring.valuation_le_one_iff] using h1
theorem val_eventually_lem_4 (q : σ.MatrixLinearNs812) (a : ι → σ.Q) : ∃ x, valDef_34 (σ.artinGaloisDef_1218 q) a = (σ.artinGaloisDef_1218 q).valuation x ∧
    ∀ᶠ i in σ.U, valDef_34 (q.1 i).1 (fun j => σ.rep (a j) i) = (q.1 i).v (σ.rep x i) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, by simp [valDef_34]; rfl, σ.combinatorics_graph_eventually_lem_28.mono fun i h => by simp [valDef_34, h]; rfl⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => (σ.artinGaloisDef_1218 q).valuation (a j)
  exact ⟨a j, le_antisymm (Finset.sup_le fun j _ => hj j)
    (Finset.le_sup (f := fun j => (σ.artinGaloisDef_1218 q).valuation (a j)) (Finset.mem_univ j)),
    (eventually_all.2 fun j' => (σ.val_iff_lem_144 q _ _).1 (hj j')).mono fun i h => le_antisymm (Finset.sup_le fun j _ => h j)
      (Finset.le_sup (f := fun j => (q.1 i).v (σ.rep (a j) i)) (Finset.mem_univ j))⟩
theorem val_iff_lem_38 {ι' : Type} [Fintype ι'] (q : σ.MatrixLinearNs812) (a : ι → σ.Q) (b : ι' → σ.Q) (x : σ.Q) :
    valDef_34 (σ.artinGaloisDef_1218 q) a ≤ (σ.artinGaloisDef_1218 q).valuation x * valDef_34 (σ.artinGaloisDef_1218 q) b ↔ ∀ᶠ i in σ.U,
      valDef_34 (q.1 i).1 (fun j => σ.rep (a j) i) ≤ (q.1 i).v (σ.rep x i) * valDef_34 (q.1 i).1 fun j => σ.rep (b j) i := by
  obtain ⟨a', h1, h2⟩ := σ.val_eventually_lem_4 q a
  obtain ⟨b', h3, h4⟩ := σ.val_eventually_lem_4 q b
  rw [h1, h3, ← map_mul, val_iff_lem_144]
  exact eventually_congr ((h2.and (h4.and (σ.combinatorics_graph_eventually_lem_20 x b'))).mono fun i h => by rw [h.1, h.2.1, h.2.2, map_mul])
def IsArtinGaloisIffPred10 (q : σ.MatrixLinearNs812) : σ.Q := ((fun i => ((q.1 i).complex_analytic_eq_lem_4 : ArtinGaloisStruct462) : σ.I → ArtinGaloisStruct462) : σ.Q)
theorem artin_galois_iff_lem_544 (q : σ.MatrixLinearNs812) : ∃ E : IntermediateField ArtinGaloisStruct462 σ.Q, ∀ a, a ∈ E ↔ ∀ᶠ i in σ.U, σ.rep a i ∈ (q.1 i).CoreArithmeticNs1252 := ⟨{
    carrier := {a | ∀ᶠ i in σ.U, σ.rep a i ∈ (q.1 i).CoreArithmeticNs1252}
    mul_mem' := fun {a b} ha hb => ((σ.combinatorics_graph_eventually_lem_20 a b).and (Eventually.and ha hb)).mono fun i h => h.1 ▸ mul_mem h.2.1 h.2.2
    add_mem' := fun {a b} ha hb => ((σ.artin_galois_iff_lem_80 a b 0 0).and (Eventually.and ha hb)).mono fun i h =>
      h.1.1 ▸ add_mem h.2.1 h.2.2
    algebraMap_mem' := fun c => (witt_subspace_mem_lem_342 c).elim fun N hN => ((σ.artin_galois_iff_lem_80 0 0 c 0).and (q.2 N hN.1)).mono fun i h =>
      h.1.2.2.2.2.1.symm ▸ hN.2 _ h.2
    inv_mem' := fun a ha => ((σ.artin_galois_iff_lem_80 a a 0 0).and ha).mono fun i h => h.1.2.2.1 ▸ inv_mem h.2 }, fun _ => Iff.rfl⟩
def IsArtinGaloisIffPred94 (q : σ.MatrixLinearNs812) : IntermediateField ArtinGaloisStruct462 σ.Q := (σ.artin_galois_iff_lem_544 q).choose
theorem artin_galois_iff_lem_262 (q : σ.MatrixLinearNs812) (a) : a ∈ σ.IsArtinGaloisIffPred94 q ↔ ∀ᶠ i in σ.U, σ.rep a i ∈ (q.1 i).CoreArithmeticNs1252 := (σ.artin_galois_iff_lem_544 q).choose_spec a
def IsArtinGaloisEventuallyPred10 (s : Set σ.MatrixLinearNs812) : ℝ≥0∞ :=
  ⨅ (T : σ.I → Set WittSubspaceNs26) (_ : ∀ q ∈ s, ∀ᶠ i in σ.U, q.1 i ∈ T i), σ.tendstoDef_22 fun i => cont_eq_lem (T i)
theorem artin_galois_le_lem_1754 {s : Set σ.MatrixLinearNs812} (T : σ.I → Set WittSubspaceNs26) (h : ∀ q ∈ s, ∀ᶠ i in σ.U, q.1 i ∈ T i) :
    σ.IsArtinGaloisEventuallyPred10 s ≤ σ.tendstoDef_22 fun i => cont_eq_lem (T i) := iInf₂_le T h
theorem artin_galois_le_lem_2140 {s : Set σ.MatrixLinearNs812} (T : σ.I → Set WittSubspaceNs26) (h : ∀ q : σ.MatrixLinearNs812, (∀ᶠ i in σ.U, q.1 i ∈ T i) → q ∈ s) :
    (σ.tendstoDef_22 fun i => cont_eq_lem (T i)) ≤ σ.IsArtinGaloisEventuallyPred10 s := by
  refine le_iInf₂ fun T' hT' => ?_
  by_cases e : ∀ n : ℕ, ∀ᶠ i in σ.U, ∃ O : WittSubspaceNs26, O ∈ T i ∧ O ∉ T' i ∧ ∀ N : ℕ, 0 < N → N ≤ n → O.v N = 1
  · obtain ⟨q, hq⟩ := σ.prod_eq_lem_8 _ (fun n n' i O l h => ⟨h.1, h.2.1, fun N h0 hN => h.2.2 N h0 (hN.trans l)⟩) e
    obtain ⟨i, h1, h2⟩ := ((hq 0).and (hT' _ (h ⟨q, fun N hN => (hq N).mono fun i h => h.2.2 N hN le_rfl⟩
      ((hq 0).mono fun i h => h.1)))).exists
    exact (h1.2.1 h2).elim
  obtain ⟨n, hn⟩ := not_forall.1 e
  refine (σ.artin_galois_le_lem_2786 (g := fun i => cont_eq_lem (T' i) + cont_eq_lem {O | O.v (n.factorial : ArtinGaloisStruct462) ≠ 1})
    ((Ultrafilter.eventually_not.2 hn).mono fun i h => (fin_place_le_lem_22 fun O hO => ?_).trans (witt_subspace_le_lem_112 _ _))).trans_eq ?_
  · refine or_iff_not_imp_left.2 fun h' e => h ⟨O, hO, h', fun N h0 hN => ?_⟩
    exact ((O.1.valuation_le_one_iff _).2 (natCast_mem _ N)).eq_or_lt.resolve_right fun l =>
      ((O.witt_subspace_iff_of_prime_lem_12.2 _).2 (((O.witt_subspace_iff_of_prime_lem_12.2 N).1 l).trans (Nat.dvd_factorial h0 hN))).ne e
  · rw [artin_galois_ne_lem_140, σ.artin_galois_eq_zero_lem_444 (abs_ne_lem_24 n.factorial_pos), add_zero]
theorem artin_galois_eq_zero_lem_528 : σ.IsArtinGaloisEventuallyPred10 ∅ = 0 := le_zero_iff.1 ((σ.artin_galois_le_lem_1754 (fun _ => ∅) fun _ h => h.elim).trans_eq
  (by rw [abs_eq_zero_lem_162]; exact σ.artin_galois_eq_zero_lem_444 ENNReal.zero_ne_top))
theorem artin_galois_le_lem_1688 (s s' : Set σ.MatrixLinearNs812) (h : s ⊆ s') : σ.IsArtinGaloisEventuallyPred10 s ≤ σ.IsArtinGaloisEventuallyPred10 s' := le_iInf₂ fun T hT => σ.artin_galois_le_lem_1754 T fun q hq => hT q (h hq)
theorem abs_le_lem_1060 (s s' : Set σ.MatrixLinearNs812) : σ.IsArtinGaloisEventuallyPred10 (s ∪ s') ≤ σ.IsArtinGaloisEventuallyPred10 s + σ.IsArtinGaloisEventuallyPred10 s' := by
  conv_rhs => simp only [IsArtinGaloisEventuallyPred10, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun T' h' => le_iInf₂ fun T h => (σ.artin_galois_le_lem_1754 (fun i => T i ∪ T' i) fun q hq => hq.elim
    (fun e => (h q e).mono fun _ => .inl) fun e => (h' q e).mono fun _ => .inr).trans ?_
  rw [← artin_galois_ne_lem_140]
  exact σ.artin_galois_le_lem_2786 (.of_forall fun i => witt_subspace_le_lem_112 _ _)
theorem abs_iff_lem_124 (a : σ.Q) : σ.IsArtinGaloisEventuallyPred10 {q | a ∉ σ.IsArtinGaloisIffPred94 q} = σ.matrix_linear_ne_zero_lem_412 a := by
  have e : ∀ q : σ.MatrixLinearNs812, a ∉ σ.IsArtinGaloisIffPred94 q ↔ ∀ᶠ i in σ.U, q.1 i ∈ {O : WittSubspaceNs26 | σ.rep a i ∉ O.CoreArithmeticNs1252} := fun q =>
    (not_congr (σ.artin_galois_iff_lem_262 q a)).trans Ultrafilter.eventually_not.symm
  rw [matrix_linear_ne_zero_lem_412, artin_galois_eventually_lem_6]
  simp only [abs_sum_le_lem_16]
  exact le_antisymm (σ.artin_galois_le_lem_1754 _ fun q => (e q).1) (σ.artin_galois_le_lem_2140 _ fun q => (e q).2)
theorem val_eventually_lem_2 (q : σ.MatrixLinearNs812) : ∀ᶠ i in σ.U, σ.rep (σ.IsArtinGaloisIffPred10 q) i = (q.1 i).complex_analytic_eq_lem_4 := σ.artin_galois_iff_lem_880 _
theorem val_ne_zero_lem_100 (q : σ.MatrixLinearNs812) : σ.IsArtinGaloisIffPred10 q ≠ 0 ∧ (σ.artinGaloisDef_1218 q).valuation (σ.IsArtinGaloisIffPred10 q) < 1 ∧
    ∀ a ∈ σ.IsArtinGaloisIffPred94 q, (σ.artinGaloisDef_1218 q).valuation a < 1 → (σ.artinGaloisDef_1218 q).valuation a ≤ (σ.artinGaloisDef_1218 q).valuation (σ.IsArtinGaloisIffPred10 q) := by
  refine ⟨fun e => ?_, (σ.val_iff_lem_94 q _).2.1.2 ((σ.val_eventually_lem_2 q).mono fun i h => h ▸ ((q.1 i).witt_subspace_iff_of_prime_lem_12.2 _).2 dvd_rfl),
    fun a ha h => (σ.val_iff_lem_144 q _ _).2 (((σ.val_eventually_lem_2 q).and (((σ.artin_galois_iff_lem_262 q a).1 ha).and ((σ.val_iff_lem_94 q _).2.1.1 h))).mono
      fun i h => h.1 ▸ (q.1 i).poly_deriv_coeff_eq_zero_lem_2.1 _ h.2.1 h.2.2)⟩
  obtain ⟨i, h1, h2⟩ := ((σ.val_eventually_lem_2 q).and σ.combinatorics_graph_eventually_lem_28).exists
  exact Nat.cast_ne_zero.2 (q.1 i).witt_subspace_iff_of_prime_lem_12.1.ne_zero (by rw [← h1, e, h2])
theorem artin_galois_mem_of_poly_deriv_lem (q : σ.MatrixLinearNs812) (χ : Polynomial σ.Q) (a) (hm : χ.Monic) (hc : ∀ i, χ.coeff i ∈ σ.IsArtinGaloisIffPred94 q ∧ χ.coeff i ∈ σ.artinGaloisDef_1218 q)
    (h0 : χ.eval a = 0) (h1 : (σ.artinGaloisDef_1218 q).valuation (χ.derivative.eval a) = 1) : a ∈ σ.IsArtinGaloisIffPred94 q := by
  obtain ⟨p, h2, h3⟩ := σ.poly_deriv_supp_eventually_lem χ
  have h4 := (eventually_all_finset χ.support).2 fun n _ =>
    ((σ.artin_galois_iff_lem_262 q _).1 (hc n).1).and ((σ.val_iff_lem_94 q _).2.2.1 (hc n).2)
  refine (σ.artin_galois_iff_lem_262 q a).2 ?_
  filter_upwards [h2, h3 a, h4, (σ.val_iff_lem_94 q _).1.1 h1, σ.artin_galois_eventually_lem_120, σ.combinatorics_graph_eventually_lem_28] with i h2 h3 h4 h5 e1 e0
  refine (q.1 i).poly_deriv_coeff_eq_zero_lem_2.2 (p i) _ ?_ (fun n => ?_) (by rw [← h3.1, h0, e0]) (h3.2 ▸ h5)
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, h2.1]
    rcases h2.2 χ.natDegree with h | h <;> rw [hm.coeff_natDegree] at h
    exacts [(one_ne_zero h.2).elim, h.2.trans e1]
  · rcases h2.2 n with h | h
    exacts [h.1 ▸ ⟨zero_mem _, zero_mem _⟩, h.2 ▸ h4 n h.1]
theorem PolynomialRingsDegreesNs.nat_deg_exists_lem_2 {σ : CoreArithmeticNs3364} {a : σ.Q} {D : ℕ} (h : σ.PolynomialRingsDegreesNs a D) : 1 ≤ D := h.exists.elim fun _ h =>
  (minpoly.natDegree_pos (Algebra.IsAlgebraic.isAlgebraic _).isIntegral).trans_le h
theorem artin_galois_eventually_lem_150 (Φ : σ.I → ℕ → Prop) (h0 : ∀ᶠ i in σ.U, Φ i 0)
    (h : ∀ m : σ.I → ℕ, (∀ᶠ i in σ.U, Φ i (m i)) → ∀ᶠ i in σ.U, Φ i (m i + 1)) (n : σ.I → ℕ) :
    ∀ᶠ i in σ.U, Φ i (n i) := by
  by_contra e
  have : ∀ᶠ i in σ.U, ∃ m, Φ i m ∧ ¬ Φ i (m + 1) := (h0.and (Ultrafilter.eventually_not.2 e)).mono fun i h =>
    by_contra fun e => h.2 (Nat.rec h.1 (fun m hm => by_contra fun e' => e ⟨m, hm, e'⟩) (n i))
  obtain ⟨m, hm⟩ := this.choice
  exact ((h m (hm.mono fun _ h => h.1)).and hm).exists.elim fun _ h => h.2.2 h.1
theorem _root_.ArtinGaloisNs3042.Over.val_eq_lem_248 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {O : ValuationSubring Ω} (h : Over k O)
    {c : k} (hc : c ≠ 0) : O.valuation (algebraMap k Ω c) = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff _).2 (h c)) ?_
  have := (O.valuation_le_one_iff _).2 (h c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 hc)))] at this
theorem _root_.ArtinGaloisNs3042.Over.mvpoly_poly_ideal_iff_lem_2 {k Ω τ : Type} [Field k] [Field Ω] [Algebra k Ω] {O : ValuationSubring Ω} (h : Over k O)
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
theorem artin_galois_eventually_lem_62 (S : WittSubspaceNs1120 ArtinGaloisStruct462) (x) (n : σ.I → ℕ) : ∀ᶠ i in σ.U, (fun j => σ.rep (σ.abelian_heights_le_lem_94 S x n j) i) = S.matrix_linear_exists_lem_20^[n i] x :=
  (eventually_all.2 fun j => σ.artin_galois_iff_lem_880 fun i => S.matrix_linear_exists_lem_20^[n i] x j).mono fun _ h => funext h
theorem artin_galois_iff_lem_680 (S : WittSubspaceNs1120 ArtinGaloisStruct462) (x) (n : σ.I → ℕ) (q : σ.MatrixLinearNs812) (hx : S.ConvexMeasureNs58 x) : valDef_34 (σ.artinGaloisDef_1218 q) (σ.abelian_heights_le_lem_94 S x n) = 1 := by
  have e : ∀ m, valDef_34 (σ.artinGaloisDef_1218 q) (σ.abelian_heights_le_lem_94 S x m) = 1 ↔ ∀ᶠ i in σ.U, valDef_34 (q.1 i).1 (S.matrix_linear_exists_lem_20^[m i] x) = 1 := fun m => by
    obtain ⟨a, h1, h2⟩ := σ.val_eventually_lem_4 q (σ.abelian_heights_le_lem_94 S x m)
    rw [h1, (σ.val_iff_lem_94 q a).1]
    exact eventually_congr ((h2.and (σ.artin_galois_eventually_lem_62 S x m)).mono fun i h => by rw [← h.1, h.2])
  refine (e n).2 (σ.artin_galois_eventually_lem_150 (fun i m => valDef_34 (q.1 i).1 (S.matrix_linear_exists_lem_20^[m] x) = 1) ((e fun _ => 0).1 ?_) (fun m h =>
    (e fun i => m i + 1).1 ?_) n)
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 (S.abs_ne_zero_lem_106 hx 0)
    exact le_antisymm (Finset.sup_le fun j _ => ((σ.artinGaloisDef_1218 q).valuation_le_one_iff _).2 (σ.val_iff_lem_408 q (x j)))
      (((σ.val_iff_lem_408 q).val_eq_lem_248 hj).ge.trans (Finset.le_sup (f := fun j => (σ.artinGaloisDef_1218 q).valuation (σ.abelian_heights_le_lem_94 S x (fun _ => 0) j))
        (Finset.mem_univ j)))
  · rw [← mvpoly_poly_eq_lem_144, (S.polynomial_rings_eq_lem_2744 (σ.artin_galois_eq_lem_4508 S hx.1 m) _ (σ.val_iff_lem_408 q)).1, (e m).2 h, one_pow]
theorem val_exists_lem_132 (S : WittSubspaceNs1120 ArtinGaloisStruct462) (x) (n : σ.I → ℕ) (D) (q : σ.MatrixLinearNs812) (hx : S.ConvexMeasureNs58 x) (hD : S.ArtinGaloisNs28 D) (h : S.MatrixLinearNs2246 D) :
    ∃ P ∈ D, (σ.artinGaloisDef_1218 q).valuation (aeval (σ.abelian_heights_le_lem_94 S x n) P) = 1 := by
  have hS : S.ArtinGaloisNs2378 := fun p hp h => (Nat.cast_ne_zero.2 hp.ne_zero h).elim
  choose G hG using fun D : Ideal S.R => (IsNoetherian.noetherian D : D.FG)
  choose p hp hp' using fun m => (σ.val_iff_lem_408 q).mvpoly_poly_ideal_iff_lem_2 (y := σ.abelian_heights_le_lem_94 S x m) fun j => ((σ.artinGaloisDef_1218 q).valuation_le_one_iff _).1
    ((Finset.le_sup (f := fun j => (σ.artinGaloisDef_1218 q).valuation (σ.abelian_heights_le_lem_94 S x m j)) (Finset.mem_univ j)).trans_eq (σ.artin_galois_iff_lem_680 S x m q hx))
  have e : ∀ m, (∀ D ∈ {D | S.ArtinGaloisNs28 D ∧ S.MatrixLinearNs2246 D}, ¬ D ≤ p m) ↔ ∀ᶠ i in σ.U, ∀ D ∈ {D | S.ArtinGaloisNs28 D ∧ S.MatrixLinearNs2246 D},
      ∃ P ∈ (G D : Set S.R), (q.1 i).v (aeval (S.matrix_linear_exists_lem_20^[m i] x) P) = 1 := fun m => by
    rw [eventually_all_finite (S.abs_eq_lem_204 hS)]
    refine forall₂_congr fun D _ => ?_
    rw [Ultrafilter.eventually_exists_mem_iff (G D).finite_toSet]
    conv_lhs => rw [← hG D, Submodule.span_le, Set.not_subset]
    refine exists_congr fun P => and_congr_right' (((hp' m P).2.2.trans (σ.val_iff_lem_94 q _).1).trans (eventually_congr ?_))
    exact ((σ.artin_galois_eventually_of_mvpoly_poly_lem_8 _ P).and (σ.artin_galois_eventually_lem_62 S x m)).mono fun i h => by rw [h.1, h.2]
  have := (e n).2 (σ.artin_galois_eventually_lem_150 (fun i m => ∀ D ∈ {D | S.ArtinGaloisNs28 D ∧ S.MatrixLinearNs2246 D}, ∃ P ∈ (G D : Set S.R),
    (q.1 i).v (aeval (S.matrix_linear_exists_lem_20^[m] x) P) = 1) ((e fun _ => 0).1 fun D hD l => ?_) (fun m h =>
      (e fun i => m i + 1).1 fun D hD l => ?_) n) D ⟨hD, h⟩
  · obtain ⟨P, h1, h2⟩ := Set.not_subset.1 this
    exact ⟨P, h1, (hp' n P).2.2.1 h2⟩
  · obtain ⟨P, h1, h2⟩ := S.artin_galois_exists_lem_820 hx hD.1 hD.2
    refine (hp' _ P).2.2.2 ?_ (l h1)
    rw [← (σ.val_iff_lem_408 q).val_eq_lem_248 h2]
    exact congrArg _ (comp_aeval_apply x (Algebra.ofId ArtinGaloisStruct462 σ.Q) P).symm
  · obtain ⟨D', h1, h2, h3⟩ := S.polynomial_rings_exists_of_ideal_prime_lem_6 hS (hp m) (fun P hP => (hp' m P).2.1.2 (by
      rw [RingHom.mem_ker.1 (σ.artin_galois_eq_lem_4508 S hx.1 m hP), map_zero]; exact zero_lt_one)) hD.1 hD.2 fun P hP =>
        Ideal.mem_comap.2 ((hp' m _).2.1.2 (by
          rw [aeval_bind₁]; exact (congrArg (fun y => (σ.artinGaloisDef_1218 q).valuation (aeval y P)) (σ.mvpoly_poly_eq_lem_144 S x m)).trans_lt
            ((hp' _ P).2.1.1 (l hP))))
    exact (e m).2 h D' ⟨h1, h2⟩ h3

section
variable {ι' B κ : Type} [Fintype ι'] [Fintype B] [Fintype κ]
def IsArtinGaloisEventuallyPred4 (j : B → σ.Q) (u : B → κ → σ.Q) (c : ℝ≥0∞) : Prop := ∃ f : σ.I → ℝ,
  (∀ᶠ i in σ.U, WittSubspaceNs766 (fun β => σ.rep (j β) i) (fun β k => σ.rep (u β k) i) (f i)) ∧ σ.convexMeasureDef_2 f ≤ c
theorem artin_galois_ne_lem_108 : σ.IsArtinGaloisEventuallyPred4 (fun _ : Unit => 1) (fun _ (_ : Unit) => 1) 0 := ⟨fun _ => 0, σ.artin_galois_eventually_lem_120.mono fun i h => by simpa only [h] using witt_subspace_ne_zero_lem_70,
  by simp [convexMeasureDef_2]⟩
theorem artin_galois_prop_lem_912 {j : B → σ.Q} {u : B → κ → σ.Q} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ ε : ℝ, 0 < ε → σ.IsArtinGaloisEventuallyPred4 j u (ENNReal.ofReal ε * c)) : σ.IsArtinGaloisEventuallyPred4 j u 0 := by
  obtain ⟨f, hf⟩ := σ.prod_eq_lem_8 (fun n i (x : ℝ) => WittSubspaceNs766 (fun β => σ.rep (j β) i) (fun β k => σ.rep (u β k) i) x ∧
    ∀ m ≤ n, (m + 1 : ℝ) * x ≤ 1 * σ.J i + 0) (fun n n' i x l h => ⟨h.1, fun m hm => h.2 m (hm.trans l)⟩) fun n => by
      have c0 := c.toReal_nonneg
      obtain ⟨f, h1, h2⟩ := h (1 / ((n + 1) * (c.toReal + 1))) (by positivity)
      have h3 : σ.convexMeasureDef_2 f < ENNReal.ofReal (1 / (n + 1)) := h2.trans_lt (by
        conv_lhs => rw [← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal c0]
        rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [n.cast_nonneg (α := ℝ)])
      filter_upwards [h1, σ.artin_galois_eventually_lem h3, σ.tendsto_eq_lem_376.eventually_ge_atTop 0] with i h1 h3 h4
      refine ⟨f i, h1, fun m hm => ?_⟩
      have : (m + 1 : ℝ) * (1 / (n + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_succ hm
      nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ m + 1)]
  refine ⟨f, (hf 0).mono fun _ h => h.1, not_lt.1 fun l => ?_⟩
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt l.ne' ENNReal.one_ne_top
  have := σ.artin_galois_le_lem_10 (by positivity) zero_le_one ((hf n).mono fun _ h => h.2 n le_rfl)
  rw [artin_galois_eventually_lem_118, ENNReal.ofReal_one, one_mul] at this
  refine hn.not_ge (le_trans (mul_le_mul_left ?_ _) this)
  rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (by linarith)
theorem artin_galois_prop_of_val_lem_30 {a : ι → σ.Q} (b : ι' → σ.Q) (ha : a ≠ 0) {j : B → σ.Q} {u : B → κ → σ.Q} {c : ℝ≥0∞}
    (hc : σ.IsArtinGaloisEventuallyPred4 j u c) (r M n : ℕ) {g : σ.Q} (hg : g ≠ 0) (s s' : Set σ.MatrixLinearNs812)
    (h0 : ∀ O : ValuationSubring σ.Q, Over ArtinGaloisStruct462 O → ∃ β, O.valuation g * valDef_34 O a ≤ O.valuation (j β) ^ r * valDef_34 O b ^ n)
    (h1 : ∀ q ∉ s', ∃ β, (∀ k, (σ.artinGaloisDef_1218 q).valuation (u β k) = 1) ∧
      (σ.artinGaloisDef_1218 q).valuation g * valDef_34 (σ.artinGaloisDef_1218 q) a ≤ (σ.artinGaloisDef_1218 q).valuation (j β) ^ r * valDef_34 (σ.artinGaloisDef_1218 q) b ^ n)
    (h2 : ∀ q ∈ s, ∃ β, (σ.artinGaloisDef_1218 q).valuation g * valDef_34 (σ.artinGaloisDef_1218 q) a ≤
      (σ.artinGaloisDef_1218 q).valuation (j β) ^ r * (σ.artinGaloisDef_1218 q).valuation (σ.IsArtinGaloisIffPred10 q) ^ (r + M) * valDef_34 (σ.artinGaloisDef_1218 q) b ^ n) :
    σ.artinGaloisDef_1432 a + M * σ.IsArtinGaloisEventuallyPred10 s ≤ n * σ.artinGaloisDef_1432 b + r * c + r * σ.IsArtinGaloisEventuallyPred10 s' := by
  obtain ⟨τ, _, b', e1, -, e2⟩ := σ.ArtinGaloisStruct116 b n
  simp only [← e1, ← val_eventually_lem_6 _ g, ← map_pow, ← map_mul] at h0 h1 h2
  rw [← σ.artin_galois_ne_zero_lem_64 a hg]
  replace ha := smul_ne_zero hg ha
  generalize g • a = a at h0 h1 h2 ha
  obtain ⟨N, hN, ht⟩ := σ.transfer a b' _ h0
  obtain ⟨f, hf, hc⟩ := hc
  have rj := eventually_all.2 fun β => σ.artin_galois_eventually_lem_54 (j β) r
  have m := σ.artin_galois_le_lem_2786 ((ht.and (hf.and (rj.and ((σ.combinatorics_graph_eventually_lem_42 ha).and e2)))).mono fun i ⟨ht, hf, rj, ha, e2⟩ =>
    (abs_exists_of_inf_place_lem (b := fun j => σ.rep (b' j) i) ha hf r M N hN (by simpa only [rj] using ht.1)
      (by simpa only [rj] using ht.2)).trans (add_le_add_left (ENNReal.ofReal_add_le.trans (add_le_add_left
        (ENNReal.ofReal_add_le.trans_eq (congrArg₂ (· + ·) ((congrArg _ e2).trans (ENNReal.ofReal_mul n.cast_nonneg))
          (ENNReal.ofReal_mul r.cast_nonneg))) _)) _))
  rw [artin_galois_ne_lem_140, artin_galois_ne_lem_140, artin_galois_ne_lem_140, artin_galois_ne_lem_140, σ.tendsto_eq_zero_lem_6 (natCast_ne_top _), σ.tendsto_eq_zero_lem_6 (natCast_ne_top _),
    σ.tendsto_eq_zero_lem_6 ofReal_ne_top, σ.tendsto_eq_zero_lem_6 ofReal_ne_top, σ.artin_galois_eq_zero_lem_444 ofReal_ne_top, add_zero, ← artin_galois_eventually_lem_6, ← artin_galois_eventually_lem_6, ← artin_galois_eventually_lem_6,
    ofReal_natCast, ofReal_natCast] at m
  refine (add_le_add_right (mul_le_mul_right (σ.artin_galois_le_lem_1754 _ fun q hq => ?_) _) _).trans (m.trans (add_le_add
    (add_le_add_right (mul_le_mul_right hc _) _) (mul_le_mul_right (σ.artin_galois_le_lem_2140 _ fun q hq => by_contra fun e => ?_) _)))
  · obtain ⟨β, h⟩ := h2 q hq
    filter_upwards [(σ.val_iff_lem_38 q _ _ _).1 h, σ.combinatorics_graph_eventually_lem_20 (j β ^ r) (σ.IsArtinGaloisIffPred10 q ^ (r + M)), rj, σ.artin_galois_eventually_lem_54 (σ.IsArtinGaloisIffPred10 q) (r + M),
      σ.val_eventually_lem_2 q] with i h e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662
    exact ⟨β, by rwa [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662] at h⟩
  · obtain ⟨β, hu, h⟩ := h1 q e
    obtain ⟨i, h, hq, e2, hu⟩ := (((σ.val_iff_lem_38 q _ _ _).1 h).and (hq.and (rj.and
      (eventually_all.2 fun k => (σ.val_iff_lem_94 q _).1.1 (hu k))))).exists
    exact hq ⟨β, hu, by rwa [e2] at h⟩
end
theorem convex_measure_eq_lem_6856 (a : ι → σ.Q) (i : ι) (M : ℕ) (h : a i ≠ 0) : M * σ.IsArtinGaloisEventuallyPred10 {q | (σ.artinGaloisDef_1218 q).valuation (a i) ≤
    (σ.artinGaloisDef_1218 q).valuation (σ.IsArtinGaloisIffPred10 q) ^ M * valDef_34 (σ.artinGaloisDef_1218 q) a} ≤ σ.artinGaloisDef_1432 a := by
  have l : ∀ O : ValuationSubring σ.Q, O.valuation (a i) ≤ valDef_34 O a := fun O =>
    Finset.le_sup (f := fun i => O.valuation (a i)) (Finset.mem_univ i)
  have v : ∀ O : ValuationSubring σ.Q, valDef_34 O (fun _ : Unit => (1 : σ.Q)) = 1 := fun O => by simp [valDef_34]
  simpa [val_eq_zero_lem] using σ.artin_galois_prop_of_val_lem_30 (a := fun _ : Unit => 1) a (fun e => one_ne_zero (congrFun e ())) σ.artin_galois_ne_lem_108 0 M 1 h
    _ ∅ (fun O _ => ⟨(), by simpa [v] using l O⟩) (fun q _ => ⟨(), by simpa [v] using l _⟩)
    fun q (hq : q ∈ {q | (σ.artinGaloisDef_1218 q).valuation (a i) ≤ (σ.artinGaloisDef_1218 q).valuation (σ.IsArtinGaloisIffPred10 q) ^ M * valDef_34 (σ.artinGaloisDef_1218 q) a}) =>
      ⟨(), by simpa [v] using hq⟩

structure ArtinGaloisNs1916 : Type 1 where
  P : Type
  O : P → ValuationSubring σ.Q
  ϖ : P → σ.Q
  CoreArithmeticNs1252 : P → IntermediateField ArtinGaloisStruct462 σ.Q
  mass : Set P → ℝ≥0∞
  matrix_linear_mem_lem_1994 : ∀ q, Over ArtinGaloisStruct462 (O q)
  prop_fld_1222 : ∀ q, ϖ q ≠ 0
  val_lt_fld_2 : ∀ q, (O q).valuation (ϖ q) < 1
  discrete : ∀ q, ∀ a ∈ CoreArithmeticNs1252 q, (O q).valuation a < 1 → (O q).valuation a ≤ (O q).valuation (ϖ q)
  matrix_linear_prop_of_ideal_matrix_lem : ∀ q (χ : Polynomial σ.Q) (a), χ.Monic → (∀ i, χ.coeff i ∈ CoreArithmeticNs1252 q ∧ χ.coeff i ∈ O q) → χ.eval a = 0 →
    (O q).valuation (χ.derivative.eval a) = 1 → a ∈ CoreArithmeticNs1252 q
  empty : mass ∅ = 0
  mono : ∀ s s', s ⊆ s' → mass s ≤ mass s'
  union : ∀ s s', mass (s ∪ s') ≤ mass s + mass s'
  abs_le_fld_20 : ∀ a, mass {q | a ∉ CoreArithmeticNs1252 q} ≤ σ.matrix_linear_ne_zero_lem_412 a
  card_le_of_ideal_prime_lem_2 : ∀ a D, σ.PolynomialRingsDegreesNs a D → σ.matrix_linear_ne_zero_lem_412 a ≤ D * mass {q | a ∉ CoreArithmeticNs1252 q}
  zero : ∀ (ι : Type) [Fintype ι] (a : ι → σ.Q) (i : ι) (M : ℕ), a i ≠ 0 →
    M * mass {q | (O q).valuation (a i) ≤ (O q).valuation (ϖ q) ^ M * valDef_34 (O q) a} ≤ σ.artinGaloisDef_1432 a
  IsSumPrimeExistsPred2 : ∀ (S : WittSubspaceNs1120 ArtinGaloisStruct462) (x) (n : σ.I → ℕ) (D) (q), S.ConvexMeasureNs58 x → S.ArtinGaloisNs28 D → S.MatrixLinearNs2246 D →
    ∃ P ∈ D, (O q).valuation (aeval (σ.abelian_heights_le_lem_94 S x n) P) = 1
  prim : ∀ (S : WittSubspaceNs1120 ArtinGaloisStruct462) (x) (n : σ.I → ℕ) (q), S.ConvexMeasureNs58 x → valDef_34 (O q) (σ.abelian_heights_le_lem_94 S x n) = 1

def coreArithmeticDef_72 : σ.ArtinGaloisNs1916 where
  P := σ.MatrixLinearNs812
  O := σ.artinGaloisDef_1218
  ϖ := σ.IsArtinGaloisIffPred10
  CoreArithmeticNs1252 := σ.IsArtinGaloisIffPred94
  mass := σ.IsArtinGaloisEventuallyPred10
  matrix_linear_mem_lem_1994 := σ.val_iff_lem_408
  prop_fld_1222 q := (σ.val_ne_zero_lem_100 q).1
  val_lt_fld_2 q := (σ.val_ne_zero_lem_100 q).2.1
  discrete q := (σ.val_ne_zero_lem_100 q).2.2
  matrix_linear_prop_of_ideal_matrix_lem := σ.artin_galois_mem_of_poly_deriv_lem
  empty := σ.artin_galois_eq_zero_lem_528
  mono := σ.artin_galois_le_lem_1688
  union := σ.abs_le_lem_1060
  abs_le_fld_20 a := (σ.abs_iff_lem_124 a).le
  card_le_of_ideal_prime_lem_2 a D h := by rw [σ.abs_iff_lem_124 a]; exact le_mul_of_one_le_left' (by exact_mod_cast h.nat_deg_exists_lem_2)
  zero _ _ a i M h := σ.convex_measure_eq_lem_6856 a i M h
  IsSumPrimeExistsPred2 := σ.val_exists_lem_132
  prim := σ.artin_galois_iff_lem_680

theorem card_le_lem_270 (s : ι → Set σ.MatrixLinearNs812) (c : ℝ≥0∞) (h : ∀ i, σ.IsArtinGaloisEventuallyPred10 (s i) ≤ c) : σ.IsArtinGaloisEventuallyPred10 (⋃ i, s i) ≤ Fintype.card ι * c := by
  classical
  have : ∀ t : Finset ι, σ.IsArtinGaloisEventuallyPred10 (⋃ i ∈ t, s i) ≤ t.card * c := fun t => by
    induction t using Finset.induction_on with
    | empty => simp [artin_galois_eq_zero_lem_528]
    | insert i t hi ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hi, Nat.cast_succ, add_mul, one_mul, add_comm]
      exact (σ.abs_le_lem_1060 _ _).trans (add_le_add (h i) ih)
  simpa using this Finset.univ
theorem card_val_abs_exists_lem (s : ι → σ.Q) (h : ∀ i, σ.ConvexMeasurePermNs (s i)) : σ.IsArtinGaloisEventuallyPred10 {q | ∃ i, s i ∉ σ.IsArtinGaloisIffPred94 q} = 0 := by
  rw [Set.setOf_exists]
  simpa using σ.card_le_lem_270 _ 0 fun i => ((σ.abs_iff_lem_124 (s i)).trans (h i).2.1).le
theorem card_val_abs_exists_lem_2 (s : ι → σ.Q) (h : ∀ a ∈ linear_recurrence_le_lem s, σ.ConvexMeasurePermNs a) (h0 : ∀ i, s i ≠ 0) :
    σ.IsArtinGaloisEventuallyPred10 {q | ∃ i, (σ.artinGaloisDef_1218 q).valuation (s i) ≠ valDef_34 (σ.artinGaloisDef_1218 q) s} ≤ Fintype.card ι * σ.artinGaloisDef_1432 s := by
  rw [Set.setOf_exists]
  refine σ.card_le_lem_270 _ _ fun i => ?_
  have h1 := σ.convex_measure_eq_lem_6856 s i 1 (h0 i)
  rw [Nat.cast_one, one_mul, ← add_zero (σ.IsArtinGaloisEventuallyPred10 _), ← σ.card_val_abs_exists_lem (fun j => s i / s j) fun j => h _ ⟨i, j, rfl⟩] at h1
  refine (σ.artin_galois_le_lem_1688 _ _ fun q hq => or_iff_not_imp_right.2 fun e => ?_).trans ((σ.abs_le_lem_1060 _ _).trans h1)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun i => (σ.artinGaloisDef_1218 q).valuation (s i)
  have p := zero_lt_iff.2 ((map_ne_zero (σ.artinGaloisDef_1218 q).valuation).2 (h0 j))
  have := (σ.val_ne_zero_lem_100 q).2.2 (s i / s j) (not_not.1 fun e' => e ⟨j, e'⟩) (by
    rw [map_div₀, div_lt_one₀ p, ← hj]
    exact lt_of_le_of_ne (Finset.le_sup (f := fun i => (σ.artinGaloisDef_1218 q).valuation (s i)) (Finset.mem_univ i)) hq)
  rwa [map_div₀, div_le_iff₀ p, ← hj, ← pow_one ((σ.artinGaloisDef_1218 q).valuation (σ.IsArtinGaloisIffPred10 q))] at this
theorem abs_exists_lem_390 (s : ι → σ.Q) (h : ∀ i, σ.ConvexMeasurePermNs (s i)) : σ.IsArtinGaloisEventuallyPred10 {q | ∃ i, s i ∉ σ.IsArtinGaloisIffPred94 q} = 0 := σ.card_val_abs_exists_lem s h
end CoreArithmeticNs3364

end
end ArtinGaloisNs3042
