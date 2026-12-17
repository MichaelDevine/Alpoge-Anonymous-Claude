module
public import Proofs.Galois.GaloisIntermediateFieldNumberField29

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs2587
open MvPolynomial

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  (c : MvpolyEvalStruct4 law V)

def AuxNs4031 (α : V → V) (D : ℕ) : Prop :=
  ∃ (N : ℕ) (g : Fin N → Fin (r + 1) → MvPolynomial (Fin (r + 1)) κ), (∀ j l, (g j l).totalDegree ≤ D) ∧
    (∀ {v x}, c.Has v x → ∃ j, (fun l => eval x (g j l)) ≠ 0) ∧
    ∀ {v x}, c.Has v x → ∀ j, (fun l => eval x (g j l)) ≠ 0 → c.Has (α v) fun l => eval x (g j l)

def auxDef_12550 (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ) : ℕ :=
  Finset.univ.sup fun p : Fin n × Fin (r + 1) => (law p.1 p.2).totalDegree

variable {c}

private theorem of_mvpoly_eval_lem_3 {α : V → V} {D : ℕ} {ι : Type} [Fintype ι]
    (g : ι → Fin (r + 1) → MvPolynomial (Fin (r + 1)) κ) (aux_sym_8921 : ∀ j l, (g j l).totalDegree ≤ D)
    (hc : ∀ {v x}, c.Has v x → ∃ j, (fun l => eval x (g j l)) ≠ 0)
    (hs : ∀ {v x}, c.Has v x → ∀ j, (fun l => eval x (g j l)) ≠ 0 → c.Has (α v) fun l => eval x (g j l)) :
    AuxNs4031 c α D :=
  ⟨Fintype.card ι, fun j => g ((Fintype.equivFin ι).symm j), fun j l => aux_sym_8921 _ l,
    fun hx => let ⟨j, hj⟩ := hc hx; ⟨Fintype.equivFin ι j, by simpa using hj⟩, fun hx _ hj => hs hx _ hj⟩

private theorem mvpoly_le_lem_63 {σ τ : Type} (f : σ → MvPolynomial τ κ) (p : MvPolynomial σ κ) {D : ℕ}
    (hf : ∀ i, (f i).totalDegree ≤ D) : (bind₁ f p).totalDegree ≤ p.totalDegree * D := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (f i ^ m i).totalDegree ≤ ∑ i ∈ m.support, m i * D :=
        Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i))
    _ = (m.sum fun _ e => e) * D := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ p.totalDegree * D := Nat.mul_le_mul_right _ (le_totalDegree hm)

theorem AuxNs4031.mono {α : V → V} {D D' : ℕ} (h : AuxNs4031 c α D) (hD : D ≤ D') :
    AuxNs4031 c α D' := by
  obtain ⟨N, g, aux_sym_8921, hc, hs⟩ := h
  exact ⟨N, g, fun j l => (aux_sym_8921 j l).trans hD, hc, hs⟩

variable (c) in
theorem aux_lem_22637 : AuxNs4031 c id 1 := by
  refine of_mvpoly_eval_lem_3 (ι := Unit) (fun _ l => X l) (fun _ l => by simp) (fun hx => ⟨(), ?_⟩)
    (fun hx _ _ => ?_)
  · simpa using c.ne_zero hx
  · simpa using hx

theorem AuxNs4031.aux_sym_60 {α β : V → V} {D D' : ℕ} (hα : AuxNs4031 c α D) (hβ : AuxNs4031 c β D') :
    AuxNs4031 c (fun v => α v - β v) ((auxDef_12550 law + 2) * max D D') := by
  obtain ⟨N, g, hg, aux_sym_8786, hgs⟩ := hα
  obtain ⟨N', h, hh, h_step_15177, h_step_7629⟩ := hβ
  have heval : ∀ (a : Fin N) (b : Fin N') (x : Fin (r + 1) → κ) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ),
      eval x (bind₁ (Sum.elim (g a) (h b)) p) =
        eval (Sum.elim (fun l => eval x (g a l)) fun l => eval x (h b l)) p := by
    intro a b x p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p s hp => cases s <;> simp [hp]
  refine of_mvpoly_eval_lem_3 (ι := Fin n × Fin N × Fin N' × Fin (r + 1) × Fin (r + 1))
    (fun k l => g k.2.1 k.2.2.2.1 * h k.2.2.1 k.2.2.2.2 * bind₁ (Sum.elim (g k.2.1) (h k.2.2.1)) (law k.1 l))
    (fun k l => ?_) (fun {v x} hx => ?_) (fun {v x} hx k hk => ?_)
  · obtain ⟨j, a, b, i, i'⟩ := k
    have h_step_25479 : (law j l).totalDegree ≤ auxDef_12550 law :=
      Finset.le_sup (f := fun p : Fin n × Fin (r + 1) => (law p.1 p.2).totalDegree) (Finset.mem_univ (j, l))
    have hsub := mvpoly_le_lem_63 (Sum.elim (g a) (h b)) (law j l) (D := max D D') (by
      rintro (s | s)
      · exact (hg a s).trans (le_max_left _ _)
      · exact (hh b s).trans (le_max_right _ _))
    refine (totalDegree_mul _ _).trans ?_
    refine (Nat.add_le_add (totalDegree_mul _ _) hsub).trans ?_
    have h1 := hg a i
    have h2 := hh b i'
    have h3 := Nat.mul_le_mul_right (max D D') h_step_25479
    nlinarith [le_max_left D D', le_max_right D D']
  · obtain ⟨a, ha⟩ := aux_sym_8786 hx
    obtain ⟨b, hb⟩ := h_step_15177 hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    obtain ⟨i', hi'⟩ := Function.ne_iff.mp hb
    obtain ⟨j, l, hl⟩ := c.complete (hgs hx a ha) (h_step_7629 hx b hb)
    refine ⟨(j, a, b, i, i'), Function.ne_iff.mpr ⟨l, ?_⟩⟩
    simp only [eval_mul, heval, Pi.zero_apply]
    exact mul_ne_zero (mul_ne_zero hi hi') hl
  · obtain ⟨j, a, b, i, i'⟩ := k
    simp only [eval_mul, heval] at hk ⊢
    set L : Fin (r + 1) → κ := fun l => eval (Sum.elim (fun l => eval x (g a l)) fun l => eval x (h b l)) (law j l)
    have hA : eval x (g a i) ≠ 0 := fun h0 => hk (funext fun l => by simp [h0])
    have hB : eval x (h b i') ≠ 0 := fun h0 => hk (funext fun l => by simp [h0])
    have hL : L ≠ 0 := fun h0 => hk (funext fun l => by
      have h1 := congrFun h0 l
      simp only [L, Pi.zero_apply] at h1
      simp [h1])
    have h_step_5195 : (fun l => eval x (g a l)) ≠ 0 := Function.ne_iff.mpr ⟨i, hA⟩
    have h_step_42629 : (fun l => eval x (h b l)) ≠ 0 := Function.ne_iff.mpr ⟨i', hB⟩
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hL
    have hdiff := c.sound (hgs hx a h_step_5195) (h_step_7629 hx b h_step_42629) j l hl
    refine (c.aux_sym_6230 hdiff).mpr ⟨eval x (g a i) * eval x (h b i'), mul_ne_zero hA hB, ?_⟩
    funext l
    simp [L]

variable (c) in
theorem aux_lem_10421 {q : ℕ} (π : Module.End ℤ V) (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q)
    (i : ℕ) : AuxNs4031 c ⇑(π ^ i) (q ^ i) := by
  have key : ∀ i v x, c.Has v x → c.Has ((π ^ i) v) fun l => x l ^ q ^ i := by
    intro i
    induction i with
    | zero => intro v x hx; simpa using hx
    | succ i ih =>
      intro v x hx
      rw [pow_succ', Module.End.mul_apply]
      simpa [← pow_mul, pow_succ] using hπ _ _ (ih v x hx)
  refine of_mvpoly_eval_lem_3 (ι := Unit) (fun _ l => X l ^ q ^ i) (fun _ l => by simp)
    (fun hx => ⟨(), ?_⟩) (fun hx _ _ => by simpa using key i _ _ hx)
  obtain ⟨l, hl⟩ := Function.ne_iff.mp (c.ne_zero hx)
  exact Function.ne_iff.mpr ⟨l, by simp only [map_pow, eval_X, Pi.zero_apply]; exact pow_ne_zero _ hl⟩


private theorem AuxNs4031.aux_lem_490 {α β : V → V} {D : ℕ} (hα : AuxNs4031 c α D)
    (hβ : AuxNs4031 c β D) : AuxNs4031 c (fun v => α v - β v) ((auxDef_12550 law + 2) * D) := by
  simpa using hα.aux_sym_60 hβ

private theorem AuxNs4031.aux_sym_256 {P : V → V} {d : ℕ} (hP : AuxNs4031 c P d) :
    AuxNs4031 c (fun _ => 0) ((auxDef_12550 law + 2) * d) := by
  simpa using hP.aux_lem_490 hP

private theorem aux_lt_lem_1330 {P : V → V} {d : ℕ} (hP : AuxNs4031 c P d) :
    ∀ t m : ℕ, m < 2 ^ t → AuxNs4031 c (fun v => m • P v) ((auxDef_12550 law + 2) ^ (4 * t + 1) * d) := by
  set E := auxDef_12550 law + 2
  have aux_sym_4735 : 0 < E := by omega
  intro t
  induction t with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by simpa using hm
    simpa using hP.aux_sym_256
  | succ t ih =>
    intro m hm
    set A := E ^ (4 * t + 1) * d with hA
    have h_step_8017 : d ≤ A := Nat.le_mul_of_pos_left d (by positivity)
    have h_step_7257 : E * d ≤ A :=
      Nat.mul_le_mul_right d (by simpa using Nat.pow_le_pow_right aux_sym_4735 (show 1 ≤ 4 * t + 1 by omega))
    have h_step_6701 : A ≤ E * A := Nat.le_mul_of_pos_left A aux_sym_4735
    have aux_sym_5406 : E ^ (4 * (t + 1) + 1) * d = E ^ 4 * A := by
      rw [hA, show 4 * (t + 1) + 1 = 4 + (4 * t + 1) by ring, pow_add, mul_assoc]
    obtain ⟨k, hm'⟩ := Nat.even_or_odd' m
    have hk : k < 2 ^ t := by rcases hm' with rfl | rfl <;> (rw [pow_succ] at hm; omega)
    have hK := ih k hk
    have aux_sym_5944 := hP.aux_sym_256.mono h_step_7257
    have hneg : AuxNs4031 c (fun v => -(k • P v)) (E * A) := by simpa using aux_sym_5944.aux_lem_490 hK
    have heven : AuxNs4031 c (fun v => (2 * k) • P v) (E * (E * A)) := by
      have h := (hK.mono h_step_6701).aux_lem_490 hneg
      have hf : (fun v => (2 * k) • P v) = fun v => k • P v - -(k • P v) := by
        funext v; rw [sub_neg_eq_add, two_mul, add_nsmul]
      rw [hf]; exact h
    have h_step_43846 : E * (E * A) ≤ E ^ 4 * A := by
      calc E * (E * A) = E ^ 2 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right aux_sym_4735 (by norm_num))
    rcases hm' with rfl | rfl
    · rw [aux_sym_5406]; exact heven.mono h_step_43846
    · have h_step_5044 : AuxNs4031 c (fun v => -P v) (E * A) := by simpa using aux_sym_5944.aux_lem_490 (hP.mono h_step_8017)
      have h := heven.aux_lem_490 (h_step_5044.mono (Nat.le_mul_of_pos_left _ aux_sym_4735))
      have hf : (fun v => (2 * k + 1) • P v) = fun v => (2 * k) • P v - -P v := by
        funext v; rw [sub_neg_eq_add, add_nsmul, one_nsmul]
      rw [hf, aux_sym_5406]
      refine h.mono ?_
      calc E * (E * (E * A)) = E ^ 3 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right aux_sym_4735 (by norm_num))

private theorem aux_lem_32813 {P : V → V} {d : ℕ} (hP : AuxNs4031 c P d) {s : ℕ} {a : ℤ}
    (ha : |a| < 2 ^ s) : AuxNs4031 c (fun v => a • P v) ((auxDef_12550 law + 2) ^ (4 * s + 2) * d) := by
  have aux_sym_4735 : 0 < auxDef_12550 law + 2 := by omega
  have aux_sym_5406 : (auxDef_12550 law + 2) ^ (4 * s + 2) * d =
      (auxDef_12550 law + 2) * ((auxDef_12550 law + 2) ^ (4 * s + 1) * d) := by
    ring
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · have hm : m < 2 ^ s := by
      have h0 : (m : ℤ) < 2 ^ s := by simpa using ha
      exact_mod_cast h0
    have h := aux_lt_lem_1330 hP s m hm
    simp only [natCast_zsmul]
    rw [aux_sym_5406]
    exact h.mono (Nat.le_mul_of_pos_left _ aux_sym_4735)
  · have hm : m < 2 ^ s := by
      have h0 : (m : ℤ) < 2 ^ s := by simpa using ha
      exact_mod_cast h0
    have h := aux_lt_lem_1330 hP s m hm
    have aux_sym_5944 := hP.aux_sym_256.mono (Nat.mul_le_mul_right d (show auxDef_12550 law + 2 ≤ (auxDef_12550 law + 2) ^ (4 * s + 1) by
      simpa using Nat.pow_le_pow_right aux_sym_4735 (show 1 ≤ 4 * s + 1 by omega)))
    rw [aux_sym_5406]
    simpa using aux_sym_5944.aux_lem_490 h

private theorem finset_sum_le_lem_64 {f : ℕ → V → V} {D : ℕ} :
    ∀ n, (∀ i ≤ n, AuxNs4031 c (f i) D) →
      AuxNs4031 c (fun v => ∑ i ∈ Finset.range (n + 1), f i v) ((auxDef_12550 law + 2) ^ (3 * n) * D) := by
  set E := auxDef_12550 law + 2
  have aux_sym_4735 : 0 < E := by omega
  intro n
  induction n with
  | zero => intro hf; simpa using hf 0 le_rfl
  | succ n ih =>
    intro hf
    have hS := ih fun i hi => hf i (by omega)
    have aux_sym_5944 := (hf 0 (by omega)).aux_sym_256
    have hneg : AuxNs4031 c (fun v => -f (n + 1) v) (E * (E * D)) := by
      simpa using aux_sym_5944.aux_lem_490 ((hf (n + 1) le_rfl).mono (Nat.le_mul_of_pos_left D aux_sym_4735))
    have hB1 : E ^ (3 * n) * D ≤ E ^ (3 * n + 2) * D :=
      Nat.mul_le_mul_right D (Nat.pow_le_pow_right aux_sym_4735 (by omega))
    have aux_sym_4104 : E * (E * D) ≤ E ^ (3 * n + 2) * D := by
      calc E * (E * D) = E ^ 2 * D := by ring
        _ ≤ E ^ (3 * n + 2) * D := Nat.mul_le_mul_right D (Nat.pow_le_pow_right aux_sym_4735 (by omega))
    have h := (hS.mono hB1).aux_lem_490 (hneg.mono aux_sym_4104)
    have hf' : (fun v => ∑ i ∈ Finset.range (n + 1 + 1), f i v) =
        fun v => ∑ i ∈ Finset.range (n + 1), f i v - -f (n + 1) v := by
      funext v; rw [Finset.sum_range_succ, sub_neg_eq_add]
    rw [hf']
    refine h.mono (le_of_eq ?_)
    rw [show 3 * (n + 1) = 3 * n + 2 + 1 by ring, pow_succ]
    ring

variable (c) in
theorem poly_coeff_le_lem_68 {q : ℕ} (π : Module.End ℤ V)
    (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) :
    ∃ M : ℕ, 0 < M ∧ ∀ K : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ (s : ℕ) (φ : Polynomial ℤ), φ.natDegree ≤ K →
      (∀ i, |φ.coeff i| < 2 ^ s) → AuxNs4031 c ⇑(Polynomial.aeval π φ) (C * M ^ s) := by
  have hQ : 0 < max q 1 := by omega
  refine ⟨(auxDef_12550 law + 2) ^ 4, by positivity, fun K => ⟨(auxDef_12550 law + 2) ^ (3 * K + 2) * max q 1 ^ K,
    by positivity, fun s φ hK h_step_36023 => ?_⟩⟩
  have h_step_12338 : ∀ i ≤ K, AuxNs4031 c (fun v => φ.coeff i • (π ^ i) v)
      ((auxDef_12550 law + 2) ^ (4 * s + 2) * max q 1 ^ K) := fun i hi =>
    aux_lem_32813 ((aux_lem_10421 c π hπ i).mono
      ((Nat.pow_le_pow_left (le_max_left q 1) i).trans (Nat.pow_le_pow_right hQ hi))) (h_step_36023 i)
  have hsum := finset_sum_le_lem_64 (f := fun i v => φ.coeff i • (π ^ i) v) K h_step_12338
  have h_step_55675 : ⇑(Polynomial.aeval π φ) = fun v => ∑ i ∈ Finset.range (K + 1), φ.coeff i • (π ^ i) v := by
    funext v
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hK)]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  rw [h_step_55675]
  refine hsum.mono (le_of_eq ?_)
  generalize auxDef_12550 law + 2 = E
  rw [← pow_mul]
  ring

end AuxNs3019.AuxNs3294.AuxNs2587
