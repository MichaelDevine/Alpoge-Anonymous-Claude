import Proofs.WittVector.WittMvpolySubmodule26
import Proofs.MvPolynomial.MvpolyNnrealFinsetLe
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapMem2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_10514 aux_sym_10514.AuxNs4199

namespace WittMvpolyNs5
variable {ι κ φ : Type} {m s k : ℕ} {τ : ι → ℝ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem aux_lem_28156 {L : Type} (v : aux_sym_384 fun _ : L => m + 1) : aux_sym_3308 p v * (p : ℝ) ^ m = (p : ℝ) ^ v.1.2 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [aux_sym_3308]
  field_simp
  ring

theorem aux_eq_lem_6587 (a : aux_sym_87 fun _ : auxDef_1121 ι φ s => m + 1) :
    aux_sym_377 p (aux_sym_2376 (m + 1) k τ) a * (p : ℝ) ^ m = aux_sym_6278 p (m + 1) k τ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [aux_sym_377, aux_sym_6278]
  | add a b ha hb => rw [aux_lem_25787, add_mul, ha, hb, aux_sym_6278, aux_sym_6278, aux_sym_6278, map_add, Nat.cast_add]
  | single v c =>
    have e : aux_sym_2376 (m + 1) k τ v.1.1 = aux_sym_6459 (m + 1) k τ v.1.1 := by
      rcases v.1.1 with l | l | l <;> simp [aux_sym_2376, aux_sym_6459]
    rw [AuxNs2270.finsupp_eq_lem_38, aux_sym_6278, Finsupp.weight_single, mul_assoc, mul_assoc, aux_lem_28156, e, smul_eq_mul]
    push_cast
    rfl

theorem aux_iff_lem_748 {N : ℕ} {F : AuxStruct4 K fun _ : auxDef_1121 ι φ s => m + 1} :
    F ∈ submoduleDef_113 p K (m + 1) k τ N ↔ F ∈ submoduleDef_45 p _ K (aux_sym_2376 (m + 1) k τ) (N / (p : ℝ) ^ m) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine forall₂_congr fun a _ => ?_
  show aux_sym_6278 p (m + 1) k τ a ≤ N ↔ aux_sym_377 p _ a ≤ _
  rw [le_div_iff₀ hp, aux_eq_lem_6587, Nat.cast_le]

theorem aux_mem_lem_337 {N : ℕ} {T : AuxStruct4 K fun _ : auxDef_1121 ι φ s => m + 1} (h : T ∈ submoduleDef_14 p K (m + 1) k τ N) :
    aux_sym_8476 K (m + 1) m.succ_pos T ∈ submoduleDef_113 p K (m + 1) k τ N := by
  classical
  have key := (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v : aux_sym_384 (fun _ : auxDef_1121 ι φ s => m + 1) =>
      ((aux_sym_6459 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).aeval_of_mvpoly_lem (aux_sym_6310.aux_mem_lem_2219 _)
    (fun v => ((aux_sym_6459 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
    (fun v => aux_sym_8476 K (m + 1) m.succ_pos (X v)) N T (fun v _ => by
      rw [aux_sym_8476, aeval_X]
      split_ifs
      · exact aux_sym_6310.aux_mono_lem_153 _ (Int.natCast_nonneg _) (aux_sym_6310.aux_sym_6440.one _)
      · exact aux_sym_6310.aux_mem_lem_2527 _ v)
    fun a ha => by rw [aux_sym_6310.finsupp_eq_lem_164]; exact congrArg _ (h ha)
  intro a ha
  have e : aeval (fun v => aux_sym_8476 K (m + 1) m.succ_pos (X v)) T = aux_sym_8476 K (m + 1) m.succ_pos T :=
    DFunLike.congr_fun (algHom_ext fun v => aeval_X _ v) T
  have := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 (e ▸ key) a ha
  rw [aux_sym_6310.finsupp_eq_lem_164] at this
  exact Int.ofNat_le.1 this

variable [Fintype κ] [DecidableEq κ]

def aux_decl_112 (κ : Type) [Fintype κ] : Finset (κ ⊕ κ) := Finset.univ.map Function.Embedding.inr

theorem aux_mem_lem_764 {x : ℝ} {B : AuxStruct4 K fun _ : κ => m + 1} (h : B ∈ submoduleDef_52 p _ K 1 1 ⊓ submoduleDef_45 p _ K 1 x) :
    ev K _ (fun i => aux_sym_3790 p (fun _ : κ ⊕ κ => m + 1) K (.inl i) * aux_sym_3790 p (fun _ : κ ⊕ κ => m + 1) K (.inr i)) B ∈
      submoduleDef_52 p _ K (aux_sym_5845 (aux_decl_112 κ)) 1 ⊓ submoduleDef_45 p _ K 1 ((2 : ℕ) * x) := by
  refine ⟨AuxNs4199.aux_mem_lem_23 _ fun a ha => ?_, AuxNs2270.aux_mem_lem_1242 (fun _ => le_rfl) (fun i => ?_) h.2⟩
  · have hi : ∀ y : κ ⊕ κ, aux_sym_6310.aux_sym_3264 (ringHomFinsetComapDef (fun _ : κ ⊕ κ => m + 1) K (m + 1) (aux_decl_112 κ) (0 : aux_sym_3628 p _ K))
        (if y ∈ aux_decl_112 κ then -1 else 0) m (aux_sym_3790 p (fun _ : κ ⊕ κ => m + 1) K y) := fun y => by
      have := ring_hom_mem_of_finset_lem (dep := fun _ : κ ⊕ κ => m + 1) (K := K) (n := m + 1) (aux_decl_112 κ) (0 : aux_sym_3628 p _ K) y
        (Nat.lt_succ_self m)
      simpa [aux_sym_3628.map] using this
    have h1 := AuxNs2270.aux_mem_lem_1066 (dep := fun _ : κ ⊕ κ => m + 1) (fun _ => le_rfl)
      (fun i => ((hi (.inl i)).mul (hi (.inr i))).aux_lem_439 (by simp [aux_decl_112])) a
    rw [aux_eq_lem_9178, AlgHom.id_apply] at h1
    exact aux_iff_lem_1923.2 fun b hb => (aux_iff_lem_1923.1 h.1 a ha).trans (aux_iff_lem_1923.1 h1 b hb)
  · exact ((mem_of_finset_lem_39 (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inl i) m).mul
      (mem_of_finset_lem_39 (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inr i) m)).aux_lem_439 (by simp)

theorem aux_lem_6728 {b : aux_sym_3628 p κ (AuxStruct4 K fun _ : auxDef_1121 ι φ s => m + 1)}
    {r : aux_sym_3628 p (auxDef_12142 κ φ s) (AuxStruct4 K fun _ : auxDef_1121 ι φ s => m + 1)} {e : κ → ℕ} {c : ℕ} (he : ∀ i, e i ≤ c)
    (hb : ∀ i, ∀ j < m + 1, (b i).coeff j ∈ submoduleDef_113 p K (m + 1) k τ (m * p ^ j) ⊓
      restrictSupport K {a : aux_sym_87 (fun _ : auxDef_1121 ι φ s => m + 1) | ∀ v, a v ≠ 0 → v.1.1 = aux_sym_6521 ∧ 0 < v.1.2})
    (hr : ∀ i, ∀ j < m + 1, (r (.inl i)).coeff j ∈ submoduleDef_14 p K (m + 1) k τ (e i * p ^ j))
    (a : aux_sym_87 fun _ : κ ⊕ κ => m + 1) :
    ∃ (N : ℕ) (β : AuxStruct4 K fun _ : auxDef_1121 ι φ s => m + 1) (a' : aux_sym_87 fun _ : auxDef_12142 κ φ s => m + 1),
      ev K _ (Sum.elim b fun i => WittVector.map (aux_sym_8476 K (m + 1) m.succ_pos).toRingHom (r (.inl i))) (monomial a 1) =
        aux_sym_8476 K (m + 1) m.succ_pos (ev K _ r (monomial a' 1)) * β ∧
      ev K _ r (monomial a' 1) ∈ submoduleDef_14 p K (m + 1) k τ N ∧ aux_sym_377 p 1 a' = aux_sym_377 p (aux_sym_5845 (aux_decl_112 κ)) a ∧
      (N : ℝ) ≤ c * aux_sym_377 p 1 a * (p : ℝ) ^ m ∧
      β ∈ submoduleDef_45 p _ K (aux_sym_2376 (m + 1) k τ) (m * aux_sym_377 p 1 a) ∧ β ∈ submoduleDef_45 p _ K 1 (m * aux_sym_377 p 1 a) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have one : ∀ (ω : auxDef_1121 ι φ s → ℝ) {x : ℝ}, 0 ≤ x → (1 : AuxStruct4 K fun _ : auxDef_1121 ι φ s => m + 1) ∈ submoduleDef_45 p _ K ω x :=
    fun ω x hx => aux_le_lem_3160 hx (by simpa using aux_mem_lem_1507 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0)
  have one' : ev K (fun _ : auxDef_12142 κ φ s => m + 1) r (monomial 0 1) ∈ submoduleDef_14 p K (m + 1) k τ 0 := fun x hx => by
    classical
    rw [monomial_zero', C_1, map_one] at hx
    rw [Finset.mem_singleton.1 (support_monomial_subset (s := 0) (a := (1 : K)) hx)]
    exact map_zero (Finsupp.weight _)
  have hm : a ∈ AddSubmonoid.closure (Set.range fun v => (Finsupp.single v 1 : aux_sym_87 fun _ : κ ⊕ κ => m + 1)) := by
    induction a using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single v c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self v)) c
  induction hm using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, 1, 0, by simp, one', by simp [aux_sym_377], by simp [aux_sym_377], one _ (by simp [aux_sym_377]), one _ (by simp [aux_sym_377])⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, β, a', e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595, aux_sym_8197⟩ := hx
    obtain ⟨N', β', a'', f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991, aux_sym_2362⟩ := hy
    have sp : ∀ {σ : Type} (u v : σ →₀ ℕ), (monomial (u + v) 1 : MvPolynomial σ K) = monomial u 1 * monomial v 1 :=
      fun u v => by rw [MvPolynomial.monomial_mul_monomial, one_mul]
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
    have hd := aux_lem_28156 (p := p) v
    have h0 := (aux_lt_lem_377 (p := p) v).le
    simp only [AuxNs2270.finsupp_eq_lem_38 v, Nat.cast_one, one_mul, Pi.one_apply]
    rw [show (monomial (Finsupp.single v 1) 1 : AuxStruct4 K fun _ : κ ⊕ κ => m + 1) = X v from rfl, aux_lem_23598]
    generalize aux_sym_6589 : aux_sym_3308 p v = d at hd h0
    obtain ⟨⟨i | i, j⟩, hj⟩ := v
    · have h1 := aux_iff_lem_748.1 (hb i j hj).1
      rw [Nat.cast_mul, Nat.cast_pow, ← hd, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] at h1
      refine ⟨0, (b i).coeff j, 0, by simp, one', by simp [aux_sym_377, aux_sym_5845, aux_decl_112],
        by rw [Nat.cast_zero]; positivity, h1,
        aux_sym_6919.2 fun z hz => le_trans (le_of_eq ?_) (aux_sym_6919.1 h1 z hz)⟩
      simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [((hb i j hj).2 hz w (Finsupp.mem_support_iff.1 hw)).1]
      rfl
    · obtain ⟨w, hw⟩ : ∃ w : aux_sym_384 fun _ : auxDef_12142 κ φ s => m + 1, w.1 = (.inl i, j) := ⟨⟨(.inl i, j), hj⟩, rfl⟩
      have aux_sym_8790 : ev K (fun _ : auxDef_12142 κ φ s => m + 1) r (monomial (Finsupp.single w 1) 1) = (r (.inl i)).coeff j := by
        rw [show (monomial (Finsupp.single w 1) 1 : AuxStruct4 K fun _ : auxDef_12142 κ φ s => m + 1) = X w from rfl, aux_lem_23598, hw]
      refine ⟨e i * p ^ j, 1, Finsupp.single w 1, by rw [aux_sym_8790, mul_one]; rfl, aux_sym_8790 ▸ hr i j hj, ?_, ?_,
        one _ (by positivity), one _ (by positivity)⟩
      · rw [AuxNs2270.finsupp_eq_lem_38, ← aux_sym_6589]
        simp [aux_sym_5845, aux_decl_112, aux_sym_3308, hw]
      · rw [mul_assoc, hd, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (he i)) (by positivity)
end WittMvpolyNs5
open WittMvpolyNs5

theorem aux_lem_20452 (hH : AuxNs5244) (hΦ : mvpolyPrimeDef_26) (hB : primeCoeffDef_2) (hP : wittMvpolyPrimeDef_20) (hR : mvpolyPrimeCoeffDef_18) : mvpolyPrimeDef_24 := by
  classical
  intro ι κ φ _ _ _ n s k hn aux_sym_10046 τ ρ u p _ hτ hρ
  rintro _ ⟨B, aux_sym_6184, rfl⟩ A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have law := hH ι φ (m + 1) s k hn τ p (aux_sym_1256.aux_sym_7932 p)
  have h_step_40700 := fun l => AuxNs1286.aux_sym_420 (m + 1) k τ l (hτ l).2
  obtain ⟨dA, h_step_17490⟩ := (hΦ ι φ (m + 1) s k hn τ p (aux_sym_1256.aux_sym_7932 p) A).2.2.1 k (((m + 1 + 1) * k ^ 2 : ℕ) * k) hA
    (aux_sym_6919.2 fun a ha => (aux_lem_31732 (ω' := fun _ => (((m + 1 + 1) * k ^ 2 : ℕ) : ℝ))
      (fun l => Nat.cast_le.2 (h_step_40700 l)) a).trans (by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (aux_sym_6919.1 hA a ha) (Nat.cast_nonneg _))
        simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
        exact Finset.sum_congr rfl fun v _ => by ring))
  have fac := aux_lem_6728 (r := mvpolyAevalDef_29 (s := s) p (m + 1) k τ ρ u) (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (AuxNs1286.aux_sym_6644 _ (ρ i) _ h_step_40700).trans (Nat.mul_le_mul_right _ (hρ i)))
    (fun i => hB ι φ (m + 1) s k τ p (aux_sym_1256.aux_sym_7932 p) (aux_sym_1547 (aux_sym_10288 (m + 1) k τ) (ρ i))) (hR ι κ φ (m + 1) s k τ ρ u p)
  have phi := hP ι κ φ (m + 1) s k hn τ ρ u p
  have aux_sym_7415 : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤ auxDef_6463 (m + 1) k := by
    have aux_sym_9569 : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := aux_sym_9569 4 (by norm_num)
    have h3 := aux_sym_9569 3 (by norm_num)
    have h4 := aux_sym_9569 1 (by norm_num)
    rw [auxDef_6463, aux_sym_6686]
    nlinarith
  have aux_sym_7269 : 2 * k ≤ aux_sym_1369 k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [aux_sym_1369]
    omega
  generalize algHomDef_25 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) (m + 1) k τ = Φ at dA h_step_17490 phi ⊢
  generalize hz : (Sum.elim (fun i => aux_sym_9925 (ι := ι) (φ := φ) (s := s) p (aux_sym_1256.aux_sym_7932 p) (m + 1)
    (aux_sym_1547 (aux_sym_10288 (m + 1) k τ) (ρ i))) fun i => WittVector.map (aux_sym_8476 (aux_sym_1256.aux_sym_7932 p) (m + 1) m.succ_pos).toRingHom
      (mvpolyAevalDef_29 (s := s) p (m + 1) k τ ρ u (.inl i))) = z at fac
  have e : Φ (ev (aux_sym_1256.aux_sym_7932 p) _ (mvpolyAevalDef_55 p (m + 1) ρ) B) = ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ ⊕ κ => m + 1) z
      (ev (aux_sym_1256.aux_sym_7932 p) _ (fun i => aux_sym_3790 p (fun _ : κ ⊕ κ => m + 1) (aux_sym_1256.aux_sym_7932 p) (.inl i) *
        aux_sym_3790 p (fun _ : κ ⊕ κ => m + 1) (aux_sym_1256.aux_sym_7932 p) (.inr i)) B) := by
    rw [aux_eq_lem_16167, aux_eq_lem_16167]
    refine DFunLike.congr_fun (aux_eq_lem_8218 fun i => ?_) B
    have t := fun y => witt_lem_63 (K := aux_sym_1256.aux_sym_7932 p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := aux_sym_6310.witt_coeff_iff_lem_4.2 fun j hj => (phi i j (Nat.lt_succ_of_le hj)).1
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (aeval (auxDef_11057 p (aux_sym_1256.aux_sym_7932 p) (m + 1)) (hom (s := s) (aux_sym_10288 (m + 1) k τ) (aux_sym_1547 (aux_sym_10288 (m + 1) k τ) (ρ i)) (ρ i))) :=
      aux_sym_6310.witt_coeff_iff_lem_4.2 fun j hj => by rw [← hz]; exact (phi i j (Nat.lt_succ_of_le hj)).2
    refine t1.trans ?_
    simp only [aux_sym_3628.map] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : Submodule (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_1121 ι φ s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ submoduleDef_45 p _ _ (aux_sym_2376 (m + 1) k τ) (auxDef_6463 (m + 1) k) ∧ auxDef_260 p _ (m + 1) k hn τ (auxDef_6463 (m + 1) k) (X * Φ A) ∈
        aux_sym_8787 p _ (m + 1) (aux_sym_1369 k) (mvpolyAevalDef_29 (s := s) p (m + 1) k τ ρ u) * submoduleDef_45 p _ _ 1 (2 * (auxDef_6463 (m + 1) k : ℝ)) :=
    ⟨(submoduleDef_45 p _ _ (aux_sym_2376 (m + 1) k τ) (auxDef_6463 (m + 1) k) ⊓ (aux_sym_8787 p _ (m + 1) (aux_sym_1369 k) (mvpolyAevalDef_29 (s := s) p (m + 1) k τ ρ u) *
      submoduleDef_45 p _ _ 1 (2 * (auxDef_6463 (m + 1) k : ℝ))).comap ({
        toFun := auxDef_260 p _ (m + 1) k hn τ (auxDef_6463 (m + 1) k)
        map_add' := fun F G => (law _ 0 F G).2.2.1
        map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[aux_sym_1256.aux_sym_7932 p] _)).comap
      (LinearMap.mulRight _ (Φ A)), fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← aux_sym_5944, e]
  refine AuxNs4199.aux_mem_lem_23 _ fun a ha => ?_
  have lo := aux_iff_lem_1923.1 (aux_mem_lem_764 aux_sym_6184).1 a ha
  have hi := aux_sym_6919.1 (aux_mem_lem_764 aux_sym_6184).2 a ha
  obtain ⟨N, β, a', e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595, aux_sym_8197⟩ := fac a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have aux_sym_5270 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * ((2 : ℕ) * (k : ℝ)) :=
    ((div_le_iff₀ hp).2 aux_sym_755).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have aux_sym_6544 := mul_le_mul_of_nonneg_left hi m0
  have aux_sym_9102 := (Nat.cast_le (α := ℝ)).2 aux_sym_7415
  have aux_sym_1323 : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have aux_sym_1492 : (0 : ℝ) ≤ m * k := by positivity
  push_cast at n1 aux_sym_6544 aux_sym_9102 dA h_step_17490 hi
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * auxDef_6463 (m + 1) k = N + N' := Nat.exists_eq_add_of_le (by
    have : (N : ℝ) ≤ auxDef_6463 (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
    rw [mul_comm]
    exact_mod_cast this)
  have aux_sym_1186 : (N' : ℝ) / (p : ℝ) ^ m = auxDef_6463 (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have aux_sym_3055 := aux_mem_lem_337 e2
  have aux_sym_2416 : β * Φ A ∈ submoduleDef_45 p _ _ (aux_sym_2376 (m + 1) k τ) (N' / (p : ℝ) ^ m) := aux_le_lem_3160 (by linarith) (aux_sym_3570 aux_sym_6595 dA)
  rw [aux_sym_5944, e1, mul_assoc]
  refine ⟨aux_le_lem_3160 (by linarith) (aux_sym_3570 (aux_iff_lem_748.1 aux_sym_3055) aux_sym_2416), ?_⟩
  rw [auxDef_260, Nat.add_sub_cancel, hN', (law N N' _ _).1 aux_sym_3055 (aux_iff_lem_748.2 aux_sym_2416), (law N 0 0 _).2.2.2.2.2.2.2.2 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1, ⟨aux_iff_lem_1923.2 fun x hx => ?_, aux_sym_6919.2 fun x hx => ?_⟩, rfl⟩
    (aux_le_lem_3160 ?_ ((law N' 0 _ 0).2.2.2.2.2.1 _ (aux_sym_3570 aux_sym_8197 h_step_17490)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), aux_sym_7858]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), aux_sym_7858]
    refine ((aux_lem_31732 (fun l => ?_) a).trans hi).trans (by exact_mod_cast aux_sym_7269)
    unfold aux_sym_5845
    split_ifs <;> simp
  · rw [Nat.add_sub_cancel]
    linarith

theorem aux_lem_20176 : auxDef_4125 := fun hH hΦ hB _ hP hR => aux_lem_20452 hH hΦ hB hP hR

end aux_sym_5167.E.AuxNs5223
