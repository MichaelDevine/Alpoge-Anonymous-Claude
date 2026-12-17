import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq57
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHomLe5
import Proofs.Derivation.DerivationMvpolyPolyLe4
import Proofs.NumberField.NumberFieldMvpolyMatrix123

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.Z.aux_sym_3900
open Matrix MvPolynomial Function Filter Topology
open aux_sym_9078.F (aux_sym_4014 mvpolyIdealComplexDef_8)
variable {K : Type} [Field K] [CharZero K] {s : ℕ} {δ : Fin s → Derivation ℚ K K} {L L₀ : Set K} {w : Fin s → K} {n : ℕ}
lemma aux_lem_20909 {κ : Type} [Finite κ] (e : κ → K) (I : Fin s → κ) (h : AlgebraicIndependent ℚ (e ∘ I)) :
    ∃ δ : Fin s → Derivation ℚ K K, AuxStruct23 δ (Set.range e ∪ Set.range e⁻¹) (e ∘ I) := by
  classical
  choose δ hδ using fun a => aux_sym_2832.K.derivation_eq_lem_22 ℚ K _ _ h ((1 : Matrix (Fin s) (Fin s) K) a)
  exact ⟨δ, (Set.finite_range _).union (Set.finite_range _), by
    rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩); exacts [.inr ⟨c, rfl⟩, .inl ⟨c, (inv_inv _).symm⟩], fun a => .inl ⟨_, rfl⟩, Matrix.ext hδ⟩
lemma aux_sym_3628.aux_sym_176 {F : Type} [Field F] [CharZero F] {y : L → F} (h : aux_sym_3628 y) (a b c : L) (k e m : ℕ) :
    ev y (a.1 ^ k * b.1 ^ e * c.1 ^ m) = y a ^ k * y b ^ e * y c ^ m := by
  have := h.aux_sym_5331 (X a ^ k * X b ^ e * X c ^ m)
  rwa [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, map_pow, map_pow, aeval_X, aeval_X, aeval_X, aeval_X,
    aeval_X, aeval_X] at this
variable [Fintype L] {ι : Type} [Fintype ι] (j : K →+* ℂ)
lemma norm_eval_ne_zero_of_mvpoly_lem (p1 : aux_sym_9078.F.aux_sym_918) (aux_sym_5026 : mvpolyIdealComplexDef_39) (ib : mvpolyPolyIdealDef_3) (S : AuxStruct23 δ L₀ w) (hL : aux_sym_899 δ L₀ (n + 1) ⊆ L) (u : ι → L) {c₀ : ι}
    (u0 : (u c₀).1 = 1) {g : MvPolynomial L ℂ} {f : (L → ℂ) → ℂ} {C : ℝ} {k e e' a : ℕ} (C0 : 0 ≤ C) (aux_sym_6713 : eval (fun a : L => j a) g ≠ 0)
    (nz : ∀ b ∉ mvpolyIdealComplexDef_8 aux_sym_4014 fun a : L => j a, ∃ y ∈ aux_sym_3093 fun a : L => j a, eval y b ≠ 0 ∧ f y ≠ 0)
    (H : ∀ y ∈ aux_sym_3093 fun a : L => j a, eval y g ≠ 0 → (∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ y' in 𝓝 y, y' ∈ aux_sym_3093 (fun a : L => j a) → f y' = F y') ∧
      ∃ x, Top δ L₀ (aux_sym_4028 y) n x ∧ ∀ c (x₁ : Fin s → K) (B : ℝ), 1 ≤ B → (∀ a, x₁ a ∈ L₀ ∧ aux_sym_4028 y (x₁ a) ≤ B) →
        ‖f y‖ * aux_sym_4028 y (u c) ^ k * aux_sym_4028 y (aux_sym_2727 δ x₁) ^ e ≤ C * B ^ e' * aux_sym_4028 y (aux_sym_2727 δ x) ^ a) :
    ∃ A ∉ mvpolyIdealComplexDef_8 aux_sym_4014 fun a : L => j a, ∃ b ∉ mvpolyIdealComplexDef_8 aux_sym_4014 fun a : L => j a,
      (∀ y ∈ aux_sym_3093 fun a : L => j a, eval y b ≠ 0 → ‖eval y A / eval y b‖ ≤ C * (1 + ‖y‖) ^ (e' + a)) ∧
      ∀ (R : Set L) (x x₁ : Fin s → L) c (p q : L), AuxNs149 δ L₀ n (Subtype.val '' R) (x ·) (x₁ ·) → p.1 = aux_sym_2727 δ (x₁ ·) →
        q.1 = (aux_sym_2727 δ (x ·))⁻¹ → ∃ Q, aux_sym_4729.Z.aux_sym_4592 (fun a : L => j a) (A * (X (u c) ^ k * X p ^ e * X q ^ a)) b R Q := by
  classical
  have pr := (p1 L aux_sym_4014 fun a => j a).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  have r1 : ∀ q ∈ aux_sym_899 δ L₀ (n + 1), q ∈ aux_sym_7723 L := fun q c => aux_lem_22892 (hL c)
  have le : ∀ y ∈ aux_sym_3093 fun a : L => j a, ∀ q ∈ L, aux_sym_4028 y q ≤ 1 + ‖y‖ := fun y hy q hq =>
    (congrArg norm ((aux_sym_9066 j hy).val ⟨q, hq⟩)).trans_le ((norm_le_pi_norm y _).trans (le_add_of_nonneg_left zero_le_one))
  have aux_sym_8744 : ∀ y ∈ aux_sym_3093 fun a : L => j a, eval y g ≠ 0 → ‖f y‖ ≤ C * (1 + ‖y‖) ^ (e' + a) := fun y hy g1 => by
    obtain ⟨x, t, aux_sym_2926⟩ := (H y hy g1).2
    have V := (aux_sym_9066 j hy).aux_sym_2124 (NormedField.toAbsoluteValue ℂ)
    have := aux_sym_2926 c₀ w _ (le_add_of_nonneg_right (norm_nonneg y)) fun a => ⟨S.mem a, le y hy _ (hL (S.mem' _ a))⟩
    rw [u0, S.aux_sym_62, show aux_sym_4028 y 1 = 1 from V.one, one_pow, one_pow, mul_one, mul_one] at this
    rw [pow_add, ← mul_assoc]
    exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (V.nn _) (le y hy _ (hL (S.aux_sym_6734 fun a => (t.1 a).1))) a)
      (by positivity))
  obtain ⟨A, b, aux_sym_3389, hb⟩ := aux_sym_5026 L _ g f (e' + a) C pr (of_mvpoly_complex_lem_61 aux_lem_25322 aux_sym_6713) fun y hy g1 => ⟨aux_sym_8744 y hy g1, (H y hy g1).1⟩
  refine ⟨A, ?_, b, aux_sym_3389, fun y hy aux_sym_8407 => (hb y hy aux_sym_8407).2 ▸ aux_sym_8744 y hy (hb y hy aux_sym_8407).1, fun R x' x₁ c p q o hp hq =>
    ib L _ _ b R pr aux_sym_3389 fun B => ⟨C * max 1 B ^ e' * max 1 B ^ a, fun y hy aux_sym_8407 hB => ?_⟩⟩
  · obtain ⟨y, hy, aux_sym_8407, f1⟩ := nz b aux_sym_3389
    exact of_mvpoly_complex_lem_61 hy fun c => f1 (by rw [(hb y hy aux_sym_8407).2, c, zero_div])
  obtain ⟨x, aux_sym_4382, aux_sym_2926⟩ := (H y hy (hb y hy aux_sym_8407).1).2
  have pt := aux_sym_9066 j hy
  have V := pt.aux_sym_2124 (NormedField.toAbsoluteValue ℂ)
  have hB' : ∀ q ∈ Subtype.val '' R, aux_sym_4028 y q ≤ max 1 B := by
    rintro _ ⟨q, hq, rfl⟩
    exact (congrArg norm (pt.val q)).trans_le ((hB q hq).trans (le_max_right _ _))
  obtain ⟨f1, f2⟩ := S.prod_eq_lem_19 V r1 (fun a => x a ∉ Subtype.val '' R) fun a => (aux_sym_4382.1 a).1
  have aux_sym_2616 := hB' _ (o.aux_sym_4537 _ fun a => ⟨f1 a, by split_ifs with c; exacts [c, o.sg _ (aux_sym_4382.1 a).1 c]⟩)
  rw [div_eq_mul_inv, show aux_sym_4028 y _ = _ from V.mul _ (r1 _ (S.aux_sym_6734 f1)) _ (r1 _ (S.inv' _ _ (S.aux_sym_6734 fun a => (o.m a).1)))] at aux_sym_2616
  have aux_sym_9157 := (mul_le_mul_of_nonneg_right (f2.trans_le (mul_le_of_le_one_left (V.nn _) (Finset.prod_le_one₀
    (fun a _ => by split_ifs <;> positivity) fun a _ => by
      split_ifs; exacts [le_rfl, pow_le_one₀ (V.nn _) (aux_sym_4382.1 a).2]))) (V.nn _)).trans aux_sym_2616
  rw [map_mul, mul_div_right_comm, ← (hb y hy aux_sym_8407).2]
  simp only [map_mul, map_pow, eval_X, norm_mul, norm_pow, ← mul_assoc]
  rw [← pt.val p, ← pt.val q, ← pt.val (u c), hp, hq]
  refine (mul_le_mul_of_nonneg_right (aux_sym_2926 c _ _ (le_max_left 1 B) fun a => ⟨(o.m a).2.1, hB' _ (o.m a).2.2⟩)
    (pow_nonneg (norm_nonneg _) a)).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (V.nn _) (norm_nonneg _)) aux_sym_9157 a) (by positivity)
end aux_sym_6671.Z.aux_sym_3900

namespace aux_sym_4729.Z.AuxNs2199
open aux_sym_6671 aux_sym_6671.Z aux_sym_6671.H MvPolynomial
open aux_sym_9078.F (aux_sym_4014 mvpolyIdealComplexDef_8)
open aux_sym_9078.aux_sym_3096 (aux_sym_4958)
variable {κ σ : Type} {η : κ → ℂ} {R : ℕ}
theorem aux_sym_79 [Finite κ] (pr : (mvpolyIdealComplexDef_8 aux_sym_4014 η).IsPrime) {a b a' b' : MvPolynomial κ ℂ} {S Q} (n : b ∉ mvpolyIdealComplexDef_8 aux_sym_4014 η)
    (e : a * b' - a' * b ∈ mvpolyIdealComplexDef_8 aux_sym_4014 η) (h : aux_sym_4592 η a b S Q) : aux_sym_4592 η a' b' S Q := by
  refine ⟨h.1, fun y hy aux_sym_8407 => ?_⟩
  obtain ⟨W, N, k⟩ : ∃ (W : MvPolynomial κ ℂ) (N : ℕ), ∀ x : κ → ℂ, eval x b' ≠ 0 →
      eval x W = eval x b' ^ N * Q.eval₂ (eval fun j : S => x j) (eval x a' / eval x b') := by
    refine ⟨((Q.map (rename Subtype.val).toRingHom).scaleRoots b').eval a', (Q.map (rename Subtype.val).toRingHom).natDegree, fun x u => ?_⟩
    have := Polynomial.scaleRoots_eval₂_mul (p := Q.map (rename (Subtype.val : S → κ)).toRingHom) (eval x) (eval x a' / eval x b') b'
    rw [mul_div_cancel₀ _ u, Polynomial.eval₂_hom, Polynomial.eval₂_map] at this
    exact this.trans (congrArg (_ * Q.eval₂ · _) (RingHom.ext fun P => eval_rename _ _ P))
  have m : b * (b' * W) ∈ mvpolyIdealComplexDef_8 aux_sym_4014 η := by
    rw [← pr.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    refine mem_vanishingIdeal_iff.2 fun x hx => show eval x _ = 0 from by_contra fun c => ?_
    rw [map_mul, map_mul, mul_eq_zero, mul_eq_zero, not_or, not_or] at c
    have v : eval x (a * b' - a' * b) = 0 := hx _ e
    rw [map_sub, map_mul, map_mul, sub_eq_zero, ← div_eq_div_iff c.1 c.2.1] at v
    exact c.2.2 (by rw [k x c.2.1, ← v, h.2 x hx c.1, mul_zero])
  have v : eval y (b' * W) = 0 := hy _ ((pr.mem_or_mem m).resolve_left n)
  rw [map_mul, k y aux_sym_8407] at v
  exact (mul_eq_zero.1 ((mul_eq_zero.1 v).resolve_left aux_sym_8407)).resolve_left (pow_ne_zero _ aux_sym_8407)
theorem aux_sym_970 (x : σ → ℂ) (P : MvPolynomial σ ℤ) : eval x (map (algebraMap ℤ ℂ) P) = aeval x P := eval_map _ _ _
theorem aux_lem_29793 {P : MvPolynomial σ ℤ} (h : AuxNs30 R P) : AuxNs30 R (map (algebraMap ℤ ℂ) P) :=
  ⟨le_trans (Finset.sup_mono (support_map_subset _ _)) h.1, fun m => by rw [coeff_map]; exact K.P.aux_sym_2284 _ (h.2 m)⟩
theorem aux_sym_10749 {k : AuxStruct297} (x : σ → k) (P : MvPolynomial σ ℤ) : ((aeval x P : k) : ℂ) = aeval (fun i => (x i : ℂ)) P := by
  induction P using MvPolynomial.induction_on <;> simp [*]
attribute [local irreducible] A
variable (b : aux_sym_6058 R)
include b
theorem aux_sym_373 {m i e s t E : ℕ} (l : m + i + e ≤ R) (l' : s ≤ R) (hE : E = 3 ^ i * e) (ht : t = 2 * E * s + s + 1) :
    t * i + 1 + (2 * s * E + (m * t + E)) + (t + E + (m * t + E)) ≤ A 1 R := by
  subst ht hE
  have : K.aux_sym_2733 (K.aux_sym_4813 b) m 0 := ⟨show m ≤ R by omega⟩
  have : K.aux_sym_2733 (K.aux_sym_4813 b) i 0 := ⟨show i ≤ R by omega⟩
  have : K.aux_sym_2733 (K.aux_sym_4813 b) e 0 := ⟨show e ≤ R by omega⟩
  have : K.aux_sym_2733 (K.aux_sym_4813 b) s 0 := ⟨l'⟩
  exact K.aux_le_lem_3231 b _
theorem aux_decl_324 : R + R + R + R ≤ A 1 R := K.aux_le_lem_3231 b _
variable [Fintype σ]
theorem aux_sym_1184 (n : Fintype.card σ ≤ R) {p : Set σ × σ × σ × σ → Prop} [Fintype {u // p u}] : Fintype.card {u // p u} ≤ A 1 R := by
  classical
  have : K.aux_sym_2733 (K.aux_sym_4813 b) (Fintype.card σ) 0 := ⟨n⟩
  refine (Fintype.card_subtype_le p).trans ?_
  simp only [Fintype.card_prod, Fintype.card_set]
  exact K.aux_le_lem_3231 b _
variable (s1 : aux_sym_9078.aux_sym_3096.aux_sym_918)
include s1
theorem alg_hom_complex_of_mvpoly_lem_7 {P : MvPolynomial σ ℤ} {D B : ℕ} (h : aux_sym_4958 P D B) (d : D ≤ R) (l : B ≤ R) : AuxNs30 R (map (algebraMap ℤ ℂ) P) :=
  aux_lem_29793 ⟨(s1 σ P D B h).1.trans d, fun m => AuxNs924.aux_lem_17504 (K := ℤ) (c := P.coeff m)
    (by exact_mod_cast ((s1 σ P D B h).2 m).trans (Nat.cast_le.2 l)) (K.P.aux_sym_105 b)⟩
theorem aux_lem_8133 (x y z : σ) {i j k : ℕ} (l : i + j + k ≤ R) : AuxNs30 R (X x ^ i * X y ^ j * X z ^ k : MvPolynomial σ ℂ) := by
  have := alg_hom_complex_of_mvpoly_lem_7 b s1 (P := X x ^ i * X y ^ j * X z ^ k) (B := 1) (fun t ρ p u => by
    have : 0 ≤ ρ := zero_le_one.trans p
    simp only [map_mul, map_pow, aeval_X, norm_mul, norm_pow, pow_add, Nat.cast_one, one_mul]
    gcongr <;> exact u _) l (K.P.aux_sym_105 b)
  simpa only [map_mul, map_pow, map_X] using this
theorem mvpoly_lem_186 (aux_sym_7098 : aux_sym_9078.aux_sym_3096.aux_sym_7320) {Q : MvPolynomial κ ℤ} (h : aux_sym_4958 Q R (2 ^ R)) (f : κ → σ) (c : κ) :
    AuxNs30 (A 1 R) (map (algebraMap ℤ ℂ) (rename f (pderiv c Q))) :=
  alg_hom_complex_of_mvpoly_lem_7 (aux_lem_12693 b (aux_le_lem_2368 1 R)) s1 (B := 2 ^ R * 2 ^ R) (fun t ρ p u => by
    rw [aeval_rename]; push_cast; exact (aux_sym_7098 _ _ _ _ c).1 h _ ρ p fun i => u _) (aux_le_lem_2368 1 R) (K.aux_le_lem_3231 b _)
end aux_sym_4729.Z.AuxNs2199

namespace aux_sym_4729.Z.AuxNs2199
open aux_sym_6671 aux_sym_6671.Z aux_sym_6671.H Matrix MvPolynomial
open aux_sym_9078.F (aux_sym_4014 mvpolyIdealComplexDef_8)
open aux_sym_9078.aux_sym_3096 (aux_sym_4958 Indep)
open aux_sym_2832.aux_sym_7288 (complexDef_631 finrankLogDef_3)
open Module (finrank)
open Height (logHeight logHeight₁)
open aux_sym_3900 (AuxStruct23 aux_sym_899 aux_sym_2727 aux_sym_1691)
attribute [local irreducible] A
theorem top (h0 : aux_sym_2832.aux_sym_7288.auxDef_6) (aux_sym_8265 : auxDef_9343) {k : AuxStruct297} [NumberField k] {ι : Type} [Fintype ι] {s n R t E a m : ℕ}
    {δ : Fin s → Derivation ℚ ℂ ℂ} {L L₀ : Set ℂ} [Fintype L] {I : Fin s → L} (S : AuxStruct23 δ L₀ (Subtype.val ∘ I)) (hL : aux_sym_899 δ L₀ (n + 1) ⊆ L)
    (u : ι → L) {c₀ : ι} (u0 : (u c₀).1 = 1) {Y : L → k} (hx : (fun q => (Y q : ℂ)) ∈ aux_sym_3093 fun a : L => RingHom.id ℂ a)
    (hI : ∀ a, I a ∈ Set.range u) {Q : L → MvPolynomial (Option (Fin s)) ℤ} (hQ : ∀ q, aux_sym_4958 (Q q) R (2 ^ R) ∧
      aeval (fun o : Option _ => o.elim q.1 (Subtype.val ∘ I)) (Q q) = 0 ∧ aeval (fun o : Option _ => o.elim (Y q) (Y ∘ I)) (pderiv none (Q q)) ≠ 0)
    {z : k} (z0 : z ≠ 0) (ht : t = 2 * E * s + s + 1) (b : aux_sym_6058 R) (l : s + Fintype.card L + a + m ≤ R) (ind : Indep (Y ∘ I) (A 4 R))
    (H : ∀ (v : AbsoluteValue k ℝ) (τ : ℝ), 0 ≤ τ → (∀ p q, v (p + q) ≤ Real.exp τ * max (v p) (v q)) → ∀ (x x₁ : Fin s → L) c (p q : L),
      aux_sym_3900.AuxNs149 δ L₀ n (Subtype.val '' {q | v (Y q) ≤ 1}) (x ·) (x₁ ·) → p.1 = aux_sym_2727 δ (x₁ ·) → q.1 = (aux_sym_2727 δ (x ·))⁻¹ →
        v (z * (Y (u c) ^ t * Y p ^ E * Y q ^ a)) ≤ Real.exp (m * τ)) :
    complexDef_631 (fun c => (Y (u c) : ℂ)) ≤ A 4 R * (finrankLogDef_3 k + finrank ℚ k) := by
  classical
  have pt : aux_sym_3900.aux_sym_3628 Y := fun P hP => k.val.injective ((aux_sym_2832.aux_sym_7288.aux_sym_5461 k.val Y P).symm.trans (aux_sym_3900.aux_sym_9066 (RingHom.id ℂ) hx P hP))
  have aux_sym_2279 : ∀ P : MvPolynomial L ℤ, aeval Subtype.val P = 0 → aeval Y P = 0 := fun P e => Subtype.ext ((aux_sym_10749 Y P).trans (aeval_eq_zero_of_mvpoly_lem_7 hx P e))
  let D : Option (Fin s) → L → k := fun c q => aeval (fun o : Option _ => o.elim (Y q) (Y ∘ I)) (pderiv c (Q q))
  have de : ∀ c (q : L), q.1 ∈ aux_sym_899 δ L₀ n → aux_sym_3900.ev Y (δ c q) = -D (some c) q / D none q := fun c q h => by
    have := aux_sym_2279 (X ⟨_, hL (S.aux_lem_18731 h c)⟩ * rename (fun o : Option _ => o.elim q I) (pderiv none (Q q)) +
      rename (fun o : Option _ => o.elim q I) (pderiv (some c) (Q q))) (by
        have := AuxNs2539.aux_decl_49 (d := δ c) (fun o : Option _ => o.elim q.1 (Subtype.val ∘ I)) (Q q)
        have e : ∀ b, δ c ((Subtype.val ∘ I) b) = if c = b then 1 else 0 := fun b => (congrFun₂ S.dual c b).trans one_apply
        rw [(hQ q).2.1, map_zero, Fintype.sum_option] at this
        simp only [Option.elim_some, Option.elim_none, e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
        rw [map_add, map_mul, aeval_of_mvpoly_option_lem_5, aeval_of_mvpoly_option_lem_5, aeval_X, mul_comm]; exact this.symm)
    rw [map_add, map_mul, aeval_of_mvpoly_option_lem_5, aeval_of_mvpoly_option_lem_5, aeval_X] at this
    exact (pt.val ⟨_, hL (S.aux_lem_18731 h c)⟩).trans (eq_div_of_mul_eq (hQ q).2.2 (eq_neg_of_add_eq_zero_left this))
  let x : ∀ b, aux_sym_1691 ι (s := s) b → k := Option.rec (fun c => Y (u c)) fun b => ![b.elim z fun a => Y (I a), b.elim z fun _ => 1]
  have aux_sym_2778 : Y (u c₀) = 1 := by rw [← pt.val, u0]; simpa using pt.aux_sym_5331 1
  have aux_sym_1504 : ∀ b, x b ≠ 0 := by
    rintro (_ | _ | a) c
    exacts [one_ne_zero (aux_sym_2778.symm.trans (congrFun c c₀)), z0 (congrFun c (0 : Fin 2)), one_ne_zero (congrFun c (1 : Fin 2))]
  have key := aux_sym_8265 k s R a m L _ (aux_sym_1691 ι) (Y ∘ I) Y (fun c q => -D (some c) q / D none q) Q x
    (fun b => b.elim t fun b => b.elim 1 fun _ => -(2 * E)) b l
    (fun q => ⟨(hQ q).1, (aeval_of_mvpoly_option_lem_5 Y q _).symm.trans (aux_sym_2279 _ ((aeval_of_mvpoly_option_lem_5 _ q _).trans (hQ q).2.1)), (hQ q).2.2, fun c =>
      (congrArg (· + _) (div_mul_cancel₀ _ (hQ q).2.2)).trans (neg_add_cancel _)⟩) ind aux_sym_1504 fun v τ t0 aux_sym_6589 => by
      obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ := aux_sym_3900.aux_sym_10277 S hL pt u u0 v z0 (E := m * τ) (t := t) (e := E) (a := a) (r := 1) fun y y₁ c o => by
        have := H v τ t0 aux_sym_6589 y y₁ c ⟨_, hL (S.aux_sym_6734 fun a => aux_sym_3900.mono (Nat.zero_le _) (o.m a).2.1)⟩
          ⟨_, hL (S.inv' _ _ (S.aux_sym_6734 fun a => (o.m a).1))⟩ o rfl rfl
        rw [← pt.aux_sym_176] at this
        rwa [pow_one]
      have e : aux_sym_3900.ev Y (aux_sym_2727 δ (y ·)) = (of fun a b => -D (some a) (y b) / D none (y b)).det :=
        (pt.det fun a b => aux_sym_3900.aux_lem_22892 (hL (S.aux_lem_18731 (aux_sym_2778 b).1 a))).trans (congrArg det (Matrix.ext fun a b => de a _ (aux_sym_2778 b).1))
      have aux_sym_7014 : ∀ b, Real.posLog (v (Y (y b))) = 0 := fun b =>
        (Real.posLog_eq_zero_iff _).2 ((abs_of_nonneg (v.nonneg _)).trans_le (aux_sym_2778 b).2)
      have s1 : ∀ b, ⨆ c, v (x (some b) c) = _ := fun b => aux_sym_3900.aux_sym_747 v _ _
      refine ⟨y, e ▸ y2, ?_⟩
      simp only [e, Function.comp_apply, pt.val, Nat.cast_one, one_mul, mul_one] at h_step_28263
      simp only [Fintype.sum_option, s1, aux_sym_7014, Option.elim_some, Option.elim_none, max_self, map_one, mul_zero, Finset.sum_const_zero, sub_zero]
      push_cast
      rw [one_mul]
      exact h_step_28263
  have a1 := Height.logHeight_nonneg (x (some none))
  have a2 : ∀ a, logHeight (x (some (some a))) ≤ logHeight (x none) := fun a => by
    obtain ⟨c, hc⟩ := hI a
    exact (congrArg (logHeight (ι := Fin 2)) (funext (Fin.forall_fin_two.2 ⟨congrArg Y hc.symm, aux_sym_2778.symm⟩))).trans_le
      (Height.logHeight_comp_le ![c, c₀] fun c => Y (u c))
  have a3 : ∑ a, logHeight (x (some (some a))) ≤ s * logHeight (x none) :=
    (Finset.sum_le_card_nsmul _ _ _ fun a _ => a2 a).trans_eq (by simp)
  have aux_sym_6438 : ∑ c, logHeight₁ ((Y ∘ I) c) = ∑ a, logHeight (x (some (some a))) :=
    Finset.sum_congr rfl fun a _ => Height.logHeight₁_eq_logHeight _
  rw [aux_sym_6438, ht] at key
  simp only [Fintype.sum_option, Option.elim_some, Option.elim_none, ← Finset.mul_sum] at key
  push_cast at key
  refine (aux_sym_2832.aux_sym_7288.finrank_complex_eq_lem_14 h0 (aux_sym_1504 none)).trans_le ((div_le_iff₀ (Nat.cast_pos.2 Module.finrank_pos)).2 ?_)
  linarith [mul_le_mul_of_nonneg_left a3 E.cast_nonneg]
end aux_sym_4729.Z.AuxNs2199
