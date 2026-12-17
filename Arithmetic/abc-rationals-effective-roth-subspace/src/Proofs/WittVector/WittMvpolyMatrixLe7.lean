import Proofs.MvPolynomial.MvpolySubmoduleLinearMapEq13
import Proofs.WittVector.WittMvpolyRingHom36
import Proofs.WittVector.WittMvpolySubmodule83
import Proofs.WittVector.WittMvpolyRingHomEq19
import Proofs.WittVector.WittMvpolySubmodule97
import Proofs.WittVector.WittMvpolyAlgHom5

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs1107
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable {ι κ φ : Type} {n s k : ℕ}

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} {τ : ι → ℝ}

private theorem aux_sym_6652 {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ} (h : x ≤ y) :
    submoduleDef_45 p dep K ω x ≤ submoduleDef_45 p dep K ω y :=
  fun _ hQ => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

omit [Fact p.Prime] in
private theorem mem_of_mvpoly_submodule_lem_3 {L A : Type} [CommRing A] [Algebra K A]
    (ψ : MvPolynomial L K →ₐ[K] A) {Z : Submodule K A} {B : MvPolynomial L K}
    (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) : ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  rw [← mul_one (B.coeff a), ← smul_eq_mul, ← smul_monomial, map_smul]
  exact Z.smul_mem _ (h a ha)

private theorem aux_eq_lem_4296 {L : Type} (v : aux_sym_384 fun _ : L => m + 1) :
    aux_sym_3308 p v * (p : ℝ) ^ m = (p : ℝ) ^ v.1.2 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [aux_sym_3308]
  field_simp
  ring

private theorem aux_eq_lem_15318 {L : Type} (v : aux_sym_384 fun _ : L => m + 1) :
    aux_sym_3308 p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m :=
  eq_div_of_mul_eq (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m).ne' (aux_eq_lem_4296 v)

omit [Fact p.Prime] in
private theorem aux_eq_lem_14080 {L : Type} {dep : L → ℕ} (c : ℝ) (a : aux_sym_87 dep) :
    aux_sym_377 p (fun _ => c) a = c * aux_sym_377 p 1 a := by
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem aux_eq_lem_8444 (a : aux_sym_87 fun _ : auxDef_6520 ι φ s => m + 1) :
    aux_sym_377 p (aux_sym_7156 (m + 1) k τ) a * (p : ℝ) ^ m = auxDef_3497 p (m + 1) k τ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [aux_sym_377, auxDef_3497]
  | add a b ha hb => rw [aux_lem_25787, add_mul, ha, hb, auxDef_3497, auxDef_3497,
      auxDef_3497, map_add, Nat.cast_add]
  | single v c =>
    have e : aux_sym_7156 (m + 1) k τ v.1.1 = aux_sym_10334 (m + 1) k τ v.1.1 := by
      rcases v.1.1 with l | l | l <;> simp [aux_sym_7156, aux_sym_10334]
    rw [AuxNs2270.finsupp_eq_lem_38, auxDef_3497, Finsupp.weight_single, mul_assoc, mul_assoc,
      aux_eq_lem_4296, e, smul_eq_mul]
    push_cast
    rfl

private theorem aux_iff_lem_1308 {N : ℕ} {F : AuxStruct4 K fun _ : auxDef_6520 ι φ s => m + 1} :
    F ∈ auxDef_8765 p K (m + 1) k τ N ↔ F ∈ submoduleDef_45 p _ K (aux_sym_7156 (m + 1) k τ) (N / (p : ℝ) ^ m) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine forall₂_congr fun a _ => ?_
  change auxDef_3497 p (m + 1) k τ a ≤ N ↔ aux_sym_377 p _ a ≤ _
  rw [le_div_iff₀ hp, aux_eq_lem_8444, Nat.cast_le]

omit [Fact p.Prime] in
private theorem aux_mem_lem_1056 {N : ℕ} {T : AuxStruct4 K fun _ : auxDef_6520 ι φ s => m + 1}
    (h : T ∈ submoduleDef_22 p K (m + 1) k τ N) :
    aux_sym_3584 K (m + 1) m.succ_pos T ∈ auxDef_8765 p K (m + 1) k τ N := by
  classical
  have key := (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v : aux_sym_384 (fun _ : auxDef_6520 ι φ s => m + 1) =>
      ((aux_sym_10334 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).aeval_of_mvpoly_lem (aux_sym_6310.aux_mem_lem_2219 _)
    (fun v => ((aux_sym_10334 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
    (fun v => aux_sym_3584 K (m + 1) m.succ_pos (X v)) N T (fun v _ => by
      rw [aux_sym_3584, aeval_X]
      split_ifs
      · exact aux_sym_6310.aux_mono_lem_153 _ (Int.natCast_nonneg _) (aux_sym_6310.aux_sym_6440.one _)
      · exact aux_sym_6310.aux_mem_lem_2527 _ v)
    fun a ha => by rw [aux_sym_6310.finsupp_eq_lem_164]; exact congrArg _ (h ha)
  intro a ha
  have e : aeval (fun v => aux_sym_3584 K (m + 1) m.succ_pos (X v)) T =
      aux_sym_3584 K (m + 1) m.succ_pos T :=
    DFunLike.congr_fun (algHom_ext fun v => aeval_X _ v) T
  have := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 (e ▸ key) a ha
  rw [aux_sym_6310.finsupp_eq_lem_164] at this
  exact Int.ofNat_le.1 this

private theorem aux_le_lem_5846 (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) :
    aux_sym_5226 n k τ l ≤ (n + 1) * k ^ 2 := by
  rw [aux_sym_5226, Nat.ceil_le, auxDef_4315]
  push_cast
  nlinarith [show (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 by positivity]

private theorem le_of_mvpoly_lem_40 {L : Type} (w : L → ℕ) (U : MvPolynomial L ℤ) (B : ℕ)
    (hw : ∀ l, w l ≤ B) : aux_sym_10427 w U ≤ U.totalDegree * B := by
  refine Finset.sup_le fun a ha => ?_
  calc Finsupp.weight w a = ∑ l ∈ a.support, a l * w l := by
        simp [Finsupp.weight_apply, Finsupp.sum]
    _ ≤ ∑ l ∈ a.support, a l * B := Finset.sum_le_sum fun l _ => Nat.mul_le_mul_left _ (hw l)
    _ = (∑ l ∈ a.support, a l) * B := (Finset.sum_mul ..).symm
    _ ≤ U.totalDegree * B := Nat.mul_le_mul_right _ (le_totalDegree ha)

private def auxDef_5287 (κ : Type) : κ ⊕ κ → ℝ := Sum.elim (fun _ => 0) fun _ => 1

private def primeDef_153 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (κ : Type) :
    aux_sym_3628 p κ (AuxStruct4 K fun _ : κ ⊕ κ => m + 1) :=
  fun i => aux_sym_3790 p _ K (.inl i) * aux_sym_3790 p _ K (.inr i)

private theorem coeff_lem_49 (ω : κ ⊕ κ → ℝ) (i : κ) {j : ℕ}
    (hj : j < m + 1) :
    IsWeightedHomogeneous (fun v : aux_sym_384 (fun _ : κ ⊕ κ => m + 1) => ω v.1.1 * aux_sym_3308 p v)
      ((primeDef_153 p K m κ i).coeff j)
      ((ω (.inl i) + ω (.inr i)) * ((p : ℝ) ^ j / (p : ℝ) ^ m)) := by
  classical
  have hf : ∀ (b : Fin 2) (t : ℕ) (ht : t < m + 1),
      Function.uncurry ![(aux_sym_3790 p (fun _ : κ ⊕ κ => m + 1) K (.inl i)).coeff,
        (aux_sym_3790 p (fun _ : κ ⊕ κ => m + 1) K (.inr i)).coeff] (b, t) =
        X (⟨(![Sum.inl i, Sum.inr i] b, t), ht⟩ : aux_sym_384 fun _ : κ ⊕ κ => m + 1) := by
    intro b t ht
    fin_cases b <;> simp [aux_sym_3790, Nat.lt_succ_iff.1 ht] <;> rfl
  rw [primeDef_153, WittVector.mul_coeff, WittVector.peval, aeval_def, eval₂_eq]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  have hw := fun b => aux_sym_4781.finset_sum_eq_zero_of_witt_lem p j hd b
  have hle : ∀ x ∈ d.support, x.2 ≤ j := fun x hx =>
    not_lt.1 fun h => Finsupp.mem_support_iff.1 hx ((hw x.1).2 x.2 h)
  have hsum : ∀ b : Fin 2, ∑ t ∈ Finset.range (j + 1),
      d (b, t) • (ω (![Sum.inl i, Sum.inr i] b) * ((p : ℝ) ^ t / (p : ℝ) ^ m)) =
        ω (![Sum.inl i, Sum.inr i] b) * ((p : ℝ) ^ j / (p : ℝ) ^ m) := fun b => by
    have h := congrArg (Nat.cast : ℕ → ℝ) (hw b).1
    push_cast at h
    rw [← h, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [nsmul_eq_mul]; ring
  have key : ∑ x ∈ d.support,
      d x • (ω (![Sum.inl i, Sum.inr i] x.1) * ((p : ℝ) ^ x.2 / (p : ℝ) ^ m)) =
        (ω (.inl i) + ω (.inr i)) * ((p : ℝ) ^ j / (p : ℝ) ^ m) := by
    rw [Finset.sum_subset (s₂ := Finset.univ ×ˢ Finset.range (j + 1))
      (fun x hx => Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2
        (Nat.lt_succ_of_le (hle x hx))⟩)
      (fun x _ hx => by rw [Finsupp.notMem_support_iff.1 hx, zero_smul]),
      Finset.sum_product, Fin.sum_univ_two, hsum, hsum]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h := (isWeightedHomogeneous_C (fun v : aux_sym_384 (fun _ : κ ⊕ κ => m + 1) => ω v.1.1 * aux_sym_3308 p v)
    (((WittVector.wittMul p j).coeff d : ℤ) : K)).mul
      (IsWeightedHomogeneous.prod d.support (fun x => Function.uncurry
        ![(aux_sym_3790 p (fun _ : κ ⊕ κ => m + 1) K (.inl i)).coeff,
          (aux_sym_3790 p (fun _ : κ ⊕ κ => m + 1) K (.inr i)).coeff] x ^ d x)
        (fun x => d x • (ω (![Sum.inl i, Sum.inr i] x.1) * ((p : ℝ) ^ x.2 / (p : ℝ) ^ m)))
        fun x hx => by
        obtain ⟨b, t⟩ := x
        rw [hf b t ((hle _ hx).trans_lt hj)]
        have := (isWeightedHomogeneous_X K (fun v : aux_sym_384 (fun _ : κ ⊕ κ => m + 1) =>
          ω v.1.1 * aux_sym_3308 p v) ⟨(![Sum.inl i, Sum.inr i] b, t), (hle _ hx).trans_lt hj⟩).pow (d (b, t))
        convert this using 2
        · rfl
        · exact congrArg (HMul.hMul _) (aux_eq_lem_15318 (p := p) (⟨(![Sum.inl i, Sum.inr i] b, t),
            (hle _ hx).trans_lt hj⟩ : aux_sym_384 fun _ : κ ⊕ κ => m + 1)).symm)
  rw [zero_add, key, map_intCast] at h
  rwa [eq_intCast]

private theorem aux_lem_17391 (ω : κ ⊕ κ → ℝ)
    (a : aux_sym_87 fun _ : κ => m + 1) :
    IsWeightedHomogeneous (fun v : aux_sym_384 (fun _ : κ ⊕ κ => m + 1) => ω v.1.1 * aux_sym_3308 p v)
      (ev K _ (primeDef_153 p K m κ) (monomial a 1))
      (aux_sym_377 p (fun i => ω (.inl i) + ω (.inr i)) a) := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod, map_prod]
  simp only [map_pow, aux_lem_23598]
  convert IsWeightedHomogeneous.prod a.support _ _ fun v _ =>
    (coeff_lem_49 (K := K) ω v.1.1 v.2).pow (a v) using 1
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, aux_eq_lem_15318]

private theorem witt_le_of_coeff_lem {b : aux_sym_3628 p κ (AuxStruct4 K fun _ : auxDef_6520 ι φ s => m + 1)}
    {r : aux_sym_3628 p (auxDef_12439 κ φ s) (AuxStruct4 K fun _ : auxDef_6520 ι φ s => m + 1)} {e : κ → ℕ} {c : ℕ}
    (he : ∀ i, e i ≤ c)
    (hb : ∀ i, ∀ j < m + 1, (b i).coeff j ∈ auxDef_8765 p K (m + 1) k τ (m * p ^ j) ⊓
      restrictSupport K {a : aux_sym_87 (fun _ : auxDef_6520 ι φ s => m + 1) |
        ∀ v, a v ≠ 0 → v.1.1 = auxDef_3010 ∧ 0 < v.1.2})
    (hr : ∀ i, ∀ j < m + 1, (r (.inl i)).coeff j ∈ submoduleDef_22 p K (m + 1) k τ (e i * p ^ j))
    (a : aux_sym_87 fun _ : κ ⊕ κ => m + 1) :
    ∃ (N : ℕ) (β : AuxStruct4 K fun _ : auxDef_6520 ι φ s => m + 1)
      (a' : aux_sym_87 fun _ : auxDef_12439 κ φ s => m + 1),
      ev K _ (Sum.elim b fun i =>
          WittVector.map (aux_sym_3584 K (m + 1) m.succ_pos).toRingHom (r (.inl i)))
          (monomial a 1) =
        aux_sym_3584 K (m + 1) m.succ_pos (ev K _ r (monomial a' 1)) * β ∧
      ev K _ r (monomial a' 1) ∈ submoduleDef_22 p K (m + 1) k τ N ∧
      aux_sym_377 p 1 a' = aux_sym_377 p (auxDef_5287 κ) a ∧ (N : ℝ) ≤ c * aux_sym_377 p 1 a * (p : ℝ) ^ m ∧
      β ∈ submoduleDef_45 p _ K (aux_sym_7156 (m + 1) k τ) (m * aux_sym_377 p 1 a) ∧
      β ∈ submoduleDef_45 p _ K 1 (m * aux_sym_377 p 1 a) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have one : ∀ (ω : auxDef_6520 ι φ s → ℝ) {x : ℝ}, 0 ≤ x →
      (1 : AuxStruct4 K fun _ : auxDef_6520 ι φ s => m + 1) ∈ submoduleDef_45 p _ K ω x := fun ω x hx => by
    have h := aux_mem_lem_1507 (Q := (0 : AuxStruct4 K fun _ : auxDef_6520 ι φ s => m + 1)) (γ := x) (p := p)
      (ω := ω) (Submodule.zero_mem _) 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h
    exact aux_sym_6652 hx h
  have one' : ev K (fun _ : auxDef_12439 κ φ s => m + 1) r (monomial 0 1) ∈
      submoduleDef_22 p K (m + 1) k τ 0 := fun x hx => by
    classical
    rw [monomial_zero', C_1, map_one] at hx
    rw [Finset.mem_singleton.1 (support_monomial_subset (s := 0) (a := (1 : K)) hx)]
    exact map_zero (Finsupp.weight _)
  have hm : a ∈ AddSubmonoid.closure
      (Set.range fun v => (Finsupp.single v 1 : aux_sym_87 fun _ : κ ⊕ κ => m + 1)) := by
    induction a using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single v c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self v)) c
  induction hm using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, 1, 0, by simp, one', by simp [aux_sym_377], by simp [aux_sym_377], one _ (by simp [aux_sym_377]),
      one _ (by simp [aux_sym_377])⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, β, a', e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595, aux_sym_8197⟩ := hx
    obtain ⟨N', β', a'', f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991, aux_sym_2362⟩ := hy
    have sp : ∀ {σ : Type} (u v : σ →₀ ℕ),
        (monomial (u + v) 1 : MvPolynomial σ K) = monomial u 1 * monomial v 1 :=
      fun u v => by rw [monomial_mul_monomial, one_mul]
    refine ⟨N + N', β * β', a' + a'', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sp, sp, map_mul, map_mul, map_mul, e1, f1]
      ring
    · rw [sp, map_mul]
      intro z hz
      obtain ⟨u, hu, v, aux_sym_6589, rfl⟩ := aux_eq_lem_6317 hz
      exact (map_add _ u v).trans (congrArg₂ (· + ·) (e2 hu) (f2 aux_sym_6589))
    · rw [aux_lem_25787, aux_lem_25787, aux_sym_7858, aux_sym_2616]
    · rw [aux_lem_25787, Nat.cast_add]
      linarith
    · rw [aux_lem_25787, mul_add]
      exact aux_sym_3570 aux_sym_6595 aux_sym_3991
    · rw [aux_lem_25787, mul_add]
      exact aux_sym_3570 aux_sym_8197 aux_sym_2362
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have hd := aux_eq_lem_4296 (p := p) v
    have h0 := (aux_lt_lem_377 (p := p) v).le
    simp only [AuxNs2270.finsupp_eq_lem_38 v, Nat.cast_one, one_mul, Pi.one_apply]
    rw [show (monomial (Finsupp.single v 1) 1 : AuxStruct4 K fun _ : κ ⊕ κ => m + 1) = X v from rfl, aux_lem_23598]
    generalize aux_sym_6589 : aux_sym_3308 p v = d at hd h0
    obtain ⟨⟨i | i, j⟩, hj⟩ := v
    · have h1 := aux_iff_lem_1308.1 (hb i j hj).1
      rw [Nat.cast_mul, Nat.cast_pow, ← hd, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] at h1
      refine ⟨0, (b i).coeff j, 0, by simp, one', by simp [aux_sym_377, auxDef_5287],
        by rw [Nat.cast_zero]; positivity, h1,
        aux_sym_6919.2 fun z hz => le_trans (le_of_eq ?_) (aux_sym_6919.1 h1 z hz)⟩
      simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [((hb i j hj).2 hz w (Finsupp.mem_support_iff.1 hw)).1]
      rfl
    · obtain ⟨w, hw⟩ : ∃ w : aux_sym_384 fun _ : auxDef_12439 κ φ s => m + 1, w.1 = (.inl i, j) :=
        ⟨⟨(.inl i, j), hj⟩, rfl⟩
      have aux_sym_8790 : ev K (fun _ : auxDef_12439 κ φ s => m + 1) r (monomial (Finsupp.single w 1) 1) =
          (r (.inl i)).coeff j := by
        rw [show (monomial (Finsupp.single w 1) 1 : AuxStruct4 K fun _ : auxDef_12439 κ φ s => m + 1) =
          X w from rfl, aux_lem_23598, hw]
      refine ⟨e i * p ^ j, 1, Finsupp.single w 1, by rw [aux_sym_8790, mul_one]; rfl, aux_sym_8790 ▸ hr i j hj, ?_, ?_,
        one _ (by positivity), one _ (by positivity)⟩
      · rw [AuxNs2270.finsupp_eq_lem_38, ← aux_sym_6589]
        simp [auxDef_5287, aux_sym_3308, hw]
      · rw [mul_assoc, hd, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (he i)) (by positivity)

end

theorem mem_of_mvpoly_prime_lem_7 (hn : 0 < n) (hnk : n ≤ k) {τ : ι → ℝ} (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4)
    (hρ : ∀ i, (ρ i).totalDegree ≤ k) {c : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n}
    (hc : c ∈ aux_sym_5167.aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyAevalDef_69 p n ρ)) {A : AuxStruct4
      (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n}
    (hA : A ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 k) :
    aux_sym_9237 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n k τ (c * A) ∈
        submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) (aux_sym_7156 n k τ) (auxDef_1843 n k) ∧
      auxDef_6793 p (aux_sym_1256.aux_sym_7932 p) n k hn τ (auxDef_1843 n k)
          (aux_sym_9237 (s := s) p (aux_sym_1256.aux_sym_7932 p) n k τ (c * A)) ∈
        aux_sym_5167.aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n (auxDef_12524 k) (mvpolyAevalDef_36 (s := s) p n k τ ρ u) *
          submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 (2 * (auxDef_1843 n k : ℝ)) := by
  classical
  obtain ⟨B, hB, rfl⟩ := hc
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hκ := fun l => aux_le_lem_5846 (m + 1) k τ l (hτ l).2
  have h_step_51673 : A ∈ submoduleDef_45 p _ _ (fun l => (aux_sym_5226 (m + 1) k τ l : ℝ))
      (((m + 1 + 1) * k ^ 2 : ℕ) * k) := aux_sym_6919.2 fun a ha =>
    (aux_lem_31732 (fun l => Nat.cast_le.2 (hκ l)) a).trans <| by
      rw [aux_eq_lem_14080]
      exact mul_le_mul_of_nonneg_left (aux_sym_6919.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨dA, h_step_17490⟩ := aux_mem_lem_1149 (s := s) (φ := φ) k τ (hn := hn) (hd := hA) (he := h_step_51673)
  have fac := witt_le_of_coeff_lem (r := mvpolyAevalDef_36 (s := s) p (m + 1) k τ ρ u)
    (b := fun i => wittFinsetSumDef p _ (m + 1) (aux_sym_10427 (aux_sym_5226 (m + 1) k τ) (ρ i)))
    (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (le_of_mvpoly_lem_40 _ (ρ i) _ hκ).trans (Nat.mul_le_mul_right _ (hρ i)))
    (fun i j hj => coeff_ne_zero_lem_9 _ (m + 1) k τ _ hj)
    (fun i j hj => coeff_mem_of_mvpoly_lem_15 (m + 1) k τ ρ u i hj)
  have aux_sym_7415 : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤
      auxDef_1843 (m + 1) k := by
    have aux_sym_9569 : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := aux_sym_9569 4 (by norm_num)
    have h3 := aux_sym_9569 3 (by norm_num)
    have h4 := aux_sym_9569 1 (by norm_num)
    rw [auxDef_1843, auxDef_4315]
    nlinarith
  have aux_sym_7269 : k ≤ auxDef_12524 k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [auxDef_12524]
    omega
  have h_step_33340 := fun i j (hj : j < m + 1) =>
    witt_coeff_lem_7 (s := s) (φ := φ) (p := p) k τ ρ i hj
  have h_step_4908 := fun i j (hj : j < m + 1) =>
    coeff_aeval_of_mvpoly_lem_8 (s := s) (p := p) k τ ρ hn u i hj
  generalize aux_sym_9237 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) (m + 1) k τ = Φ at dA h_step_17490 h_step_33340 ⊢
  generalize hz : (Sum.elim (fun i => wittFinsetSumDef (ι := ι) (φ := φ) (s := s) p
    (aux_sym_1256.aux_sym_7932 p) (m + 1) (aux_sym_10427 (aux_sym_5226 (m + 1) k τ) (ρ i))) fun i =>
      WittVector.map (aux_sym_3584 (aux_sym_1256.aux_sym_7932 p) (m + 1) m.succ_pos).toRingHom
        (mvpolyAevalDef_36 (s := s) p (m + 1) k τ ρ u (.inl i))) = z at fac
  have e : Φ.comp (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => m + 1) (mvpolyAevalDef_69 p (m + 1) ρ)) =
      (ev (aux_sym_1256.aux_sym_7932 p) _ z).comp (ev _ _ (primeDef_153 p (aux_sym_1256.aux_sym_7932 p) m κ)) := by
    refine AlgHom.ext fun Q => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aux_eq_lem_16167, aux_eq_lem_16167]
    refine DFunLike.congr_fun (aux_eq_lem_8218 fun i => ?_) Q
    have t := fun y => witt_lem_63 (K := aux_sym_1256.aux_sym_7932 p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := aux_sym_6310.witt_coeff_iff_lem_4.2 fun j hj => h_step_33340 i j (Nat.lt_succ_of_le hj)
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (aeval (auxDef_11982 p (aux_sym_1256.aux_sym_7932 p) (m + 1)) (aux_sym_45 (s := s)
          (aux_sym_5226 (m + 1) k τ) (aux_sym_10427 (aux_sym_5226 (m + 1) k τ) (ρ i)) (ρ i))) :=
      aux_sym_6310.witt_coeff_iff_lem_4.2 fun j hj => by rw [← hz]; exact h_step_4908 i j (Nat.lt_succ_of_le hj)
    refine t1.trans ?_
    simp only [aux_sym_3628.map, primeDef_153] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : Submodule (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p)
      fun _ : auxDef_6520 ι φ s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ submoduleDef_45 p _ _ (aux_sym_7156 (m + 1) k τ) (auxDef_1843 (m + 1) k) ∧
        auxDef_6793 p _ (m + 1) k hn τ (auxDef_1843 (m + 1) k) (X * Φ A) ∈
          aux_sym_5167.aux_sym_8787 p _ (m + 1) (auxDef_12524 k) (mvpolyAevalDef_36 (s := s) p (m + 1) k τ ρ u) *
            submoduleDef_45 p _ _ 1 (2 * (auxDef_1843 (m + 1) k : ℝ)) :=
    ⟨(submoduleDef_45 p _ _ (aux_sym_7156 (m + 1) k τ) (auxDef_1843 (m + 1) k) ⊓
      (aux_sym_5167.aux_sym_8787 p _ (m + 1) (auxDef_12524 k) (mvpolyAevalDef_36 (s := s) p (m + 1) k τ ρ u) *
        submoduleDef_45 p _ _ 1 (2 * (auxDef_1843 (m + 1) k : ℝ))).comap
      ({ toFun := auxDef_6793 p _ (m + 1) k hn τ (auxDef_1843 (m + 1) k)
         map_add' := aux_lem_17306 _
         map_smul' := aux_eq_lem_14415 _ } : _ →ₗ[aux_sym_1256.aux_sym_7932 p] _)).comap
        (LinearMap.mulRight _ (Φ A)),
      fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← aux_sym_5944, ← AlgHom.comp_apply, e]
  refine mem_of_mvpoly_submodule_lem_3 _ fun a ha => ?_
  rw [AlgHom.comp_apply]
  refine mem_of_mvpoly_submodule_lem_3 _ fun b hb => ?_
  have lo : aux_sym_377 p (auxDef_5287 κ) b = aux_sym_377 p 1 a :=
    (aux_lem_17391 _ a (mem_support_iff.1 hb)).trans
      (by simp [auxDef_5287, aux_eq_lem_14080])
  have hi : aux_sym_377 p 1 b = 2 * aux_sym_377 p 1 a :=
    (aux_lem_17391 1 a (mem_support_iff.1 hb)).trans
      (by rw [← aux_eq_lem_14080]; norm_num)
  have aux_sym_4153 := aux_iff_lem_1923.1 hB.1 a ha
  have hak := aux_sym_6919.1 hB.2 a ha
  obtain ⟨N, β, a', e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595, aux_sym_8197⟩ := fac b
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * (2 * (k : ℝ)) := by
    rw [div_le_iff₀ hp]
    refine aux_sym_755.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      hp.le)
    linarith
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have aux_sym_6544 : (m : ℝ) * aux_sym_377 p 1 b ≤ m * (2 * k) := mul_le_mul_of_nonneg_left (by linarith) m0
  have aux_sym_9102 := (Nat.cast_le (α := ℝ)).2 aux_sym_7415
  have aux_sym_1323 : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have aux_sym_1492 : (0 : ℝ) ≤ (m + 1) * k := by positivity
  push_cast at n1 aux_sym_9102 dA h_step_17490
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * auxDef_1843 (m + 1) k = N + N' :=
    Nat.exists_eq_add_of_le (by
      have : (N : ℝ) ≤ auxDef_1843 (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
      rw [mul_comm]
      exact_mod_cast this)
  have aux_sym_1186 : (N' : ℝ) / (p : ℝ) ^ m = auxDef_1843 (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have aux_sym_3055 := aux_mem_lem_1056 e2
  have aux_sym_2416 : β * Φ A ∈ submoduleDef_45 p _ _ (aux_sym_7156 (m + 1) k τ) (N' / (p : ℝ) ^ m) :=
    aux_sym_6652 (by linarith) (aux_sym_3570 aux_sym_6595 dA)
  rw [aux_sym_5944, e1, mul_assoc]
  refine ⟨aux_sym_6652 (by linarith) (aux_sym_3570 (aux_iff_lem_1308.1 aux_sym_3055) aux_sym_2416), ?_⟩
  rw [auxDef_6793, Nat.add_sub_cancel, hN', aux_lem_890 aux_sym_3055 (aux_iff_lem_1308.2 aux_sym_2416),
    aux_eq_lem_16196 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1, ⟨aux_iff_lem_1923.2 fun x hx => ?_, aux_sym_6919.2 fun x hx => ?_⟩,
    rfl⟩ (aux_sym_6652 ?_ (aux_mem_lem_1869 (aux_sym_3570 aux_sym_8197 h_step_17490)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), aux_sym_7858, lo]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), aux_sym_7858, lo]
    exact hak.trans (by exact_mod_cast aux_sym_7269)
  · rw [Nat.add_sub_cancel]
    linarith

end aux_sym_4781.AuxNs1107
